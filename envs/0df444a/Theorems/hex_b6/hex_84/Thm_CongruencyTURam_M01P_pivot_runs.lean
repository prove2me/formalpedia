-- Prove2me | Theorems.hex_b6.hex_84.Thm_CongruencyTURam_M01P_pivot_runs
-- name    : CongruencyTURam.M01P.pivot_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T13:29:25.721846+00:00
-- url     : https://prove2.me/theorems/b68453a0-bd12-51eb-98d5-124d9f174965
-- title:
--   Integer RAM pivot kernel on a $\{-1,0,1\}$ tableau
-- statement:
--   **Setting.** The integer RAM of `CongruencyTU_Machine` acts on a register file $r:\mathbb N\to\mathbb Z$; programs are statements of the structured language `Stmt` of `CongruencyTU_RamToolkit`. For an invariant $\mathrm{Inv}$, a statement $S$, a register file $r$, a postcondition $P$ and a budget $c$, $\mathrm{Runs}(\mathrm{Inv},S,r,P,c)$ means that $S$ started in $r$ terminates in a register file $r'$ with $P(r')$ after at most $c$ executed instructions, and every intermediate register file satisfies $\mathrm{Inv}$. Throughout, $\mathrm{Inv}=\mathrm{Fits}(B_b)$: every register is smaller than $2^{B_b}$ in absolute value.
--
--   An environment $E$ supplies the value bound $V$ and the bit bound $B_b$. A layout $L$ supplies $k$, $n$, $m=k+n$ and disjoint memory regions with bases $b_M,b_N,b_R,b_W,b_V,b_A,b_{Row},b_{Col},b_{Out}$, all below $\mathrm{top}$. $\mathrm{Consts}(L,r)$ says that registers $2,\dots,24$ and $47$ hold the layout constants (for example $r(11)=n$, $r(13)=n-1$, $r(14)=m-1$). $\mathrm{Bounded}(V,r)$ means $|r(x)|\le V$ for every $x$. $\mathrm{TabAt}(r,b,n,m,X)$ means $r(b+hn+l)=X_{h,l}$ for $h<m$, $l<n$ (row-major storage). $\mathrm{VecAt}(r,b,\ell,u)$ means $r(b+i)=u_i$ for $i<\ell$, and $\mathrm{InReg}(x,b,\ell)$ means $b\le x<b+\ell$.
--
--   Assume $\mathrm{Bounded}(V,r)$, $\mathrm{Consts}(L,r)$ and $\mathrm{top}\le V$. Let $X<29$ be a register holding a base address $b_X=r(X)$ with $b_M\le b_X$ and $b_X+mn\le b_{Row}$, and let an $m\times n$ table $A$ be stored at $b_X$. Let $i<m$ and $j<n$ be held in registers $r_i\in\{32,35\}$ and $r_j=31$, and suppose $|A_{h,l}|\le 1$ for all entries.
--
--   Then `pivot X ri rj` terminates within $40(m+1)(n+1)$ instructions in a register file bounded by $V$ that stores at $b_X$ the pivoted table
--   $$\mathrm{piv}(A,i,j)_{h,l}=A_{h,l}-A_{i,j}\,A_{h,j}\,A_{i,l}\qquad(h<m,\ l<n).$$
--   Every cell is unchanged except the scratch registers $29,30,37,\dots,42$, the table region $[b_X,b_X+mn)$ and the snapshot regions $[b_{Row},b_{Row}+n)$ and $[b_{Col},b_{Col}+m)$.
--
--   This is one of the correctness lemmas for the integer RAM implementation of the Lemma 7 reference algorithm; together they prove `CongruencyTU.lemma_7_ram`.
-- source:
--   Auxiliary RAM-verification lemma for the formalization of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3, Lemma 7 (p. 5). Original to this Lean development: it states the correctness of one part of the integer RAM program that implements the reference algorithm `outF` of the published definition `CongruencyTU_Lemma7Flat`. Lean source: Lean/Ram/M01Kernels.lean, declaration `pivot_runs`.

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Logic.Function.Iterate
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_0f.hex_1e.Def_CongruencyTU_M01RamProgram
import Definitions.hex_60.hex_13.Def_CongruencyTU_M01RamSpecs

open CongruencyTU CongruencyTURam CongruencyTURam.M01F CongruencyTURam.M01P

theorem CongruencyTURam.M01P.pivot_runs (E : Env) (L : Lay) {X ri rj bX i j : ℕ} {Xt : Tb} {r : ℕ → ℤ}
    (hXr : X < 29) (hri : ri = 32 ∨ ri = 35) (hrj : rj = 31)
    (hr : Bounded E.V r) (hc : Consts L r) (htop : (L.top : ℤ) ≤ E.V)
    (hbX : r X = bX) (hlay : L.bM ≤ bX ∧ bX + L.m * L.n ≤ L.bRow)
    (hi : i < L.m) (hj : j < L.n) (hri' : r ri = i) (hrj' : r rj = j)
    (hXt : TabAt r bX L.n L.m Xt)
    (hsmall : ∀ h < L.m, ∀ l < L.n, |Xt h l| ≤ 1) :
    Runs (Fits E.Bb) (pivot X ri rj) r
      (fun r' => Bounded E.V r' ∧ TabAt r' bX L.n L.m (piv Xt i j) ∧
        ∀ x, x ∉ [29, 30, 37, 38, 39, 40, 41, 42] → ¬ InReg x bX (L.m * L.n) →
          ¬ InReg x L.bRow L.n → ¬ InReg x L.bCol L.m → r' x = r x)
      (40 * (L.m + 1) * (L.n + 1)) := by sorry
