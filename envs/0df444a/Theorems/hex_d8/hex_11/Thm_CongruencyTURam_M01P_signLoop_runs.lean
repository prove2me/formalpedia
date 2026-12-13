-- Prove2me | Theorems.hex_d8.hex_11.Thm_CongruencyTURam_M01P_signLoop_runs
-- name    : CongruencyTURam.M01P.signLoop_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T13:29:47.139626+00:00
-- url     : https://prove2.me/theorems/d81196ad-aebf-5d64-99f6-6fe382039562
-- title:
--   Integer RAM signed column copy of the Lemma 7 ray search
-- statement:
--   **Setting.** The integer RAM of `CongruencyTU_Machine` acts on a register file $r:\mathbb N\to\mathbb Z$; programs are statements of the structured language `Stmt` of `CongruencyTU_RamToolkit`. For an invariant $\mathrm{Inv}$, a statement $S$, a register file $r$, a postcondition $P$ and a budget $c$, $\mathrm{Runs}(\mathrm{Inv},S,r,P,c)$ means that $S$ started in $r$ terminates in a register file $r'$ with $P(r')$ after at most $c$ executed instructions, and every intermediate register file satisfies $\mathrm{Inv}$. Throughout, $\mathrm{Inv}=\mathrm{Fits}(B_b)$: every register is smaller than $2^{B_b}$ in absolute value.
--
--   An environment $E$ supplies the value bound $V$ and the bit bound $B_b$. A layout $L$ supplies $k$, $n$, $m=k+n$ and disjoint memory regions with bases $b_M,b_N,b_R,b_W,b_V,b_A,b_{Row},b_{Col},b_{Out}$, all below $\mathrm{top}$. $\mathrm{Consts}(L,r)$ says that registers $2,\dots,24$ and $47$ hold the layout constants (for example $r(11)=n$, $r(13)=n-1$, $r(14)=m-1$). $\mathrm{Bounded}(V,r)$ means $|r(x)|\le V$ for every $x$. $\mathrm{TabAt}(r,b,n,m,X)$ means $r(b+hn+l)=X_{h,l}$ for $h<m$, $l<n$ (row-major storage). $\mathrm{VecAt}(r,b,\ell,u)$ means $r(b+i)=u_i$ for $i<\ell$, and $\mathrm{InReg}(x,b,\ell)$ means $b\le x<b+\ell$.
--
--   Assume $\mathrm{Bounded}(V,r)$, $\mathrm{Consts}(L,r)$ and $\mathrm{top}\le V$. Let an $m\times n$ table $A$ be stored at $b_N$, $j=r(31)<n$, $\sigma=r(44)\in\{1,-1\}$, and $|A_{h,j}|\le 1$ for $h<m$.
--
--   Then `signLoop` terminates within $30(m+1)$ instructions in a register file bounded by $V$ that stores the vector $a_h=\sigma A_{h,j}$ $(h<m)$ at $b_A$. It changes no cell other than registers $29,37,38,39$ and $[b_A,b_A+m)$.
--
--   This is one of the correctness lemmas for the integer RAM implementation of the Lemma 7 reference algorithm; together they prove `CongruencyTU.lemma_7_ram`.
-- source:
--   Auxiliary RAM-verification lemma for the formalization of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3, Lemma 7 (p. 5). Original to this Lean development: it states the correctness of one part of the integer RAM program that implements the reference algorithm `outF` of the published definition `CongruencyTU_Lemma7Flat`. Lean source: Lean/Ram/M01Kernels.lean, declaration `signLoop_runs`.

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

theorem CongruencyTURam.M01P.signLoop_runs (E : Env) (L : Lay) {Xt : Tb} {j : ℕ} {sg : ℤ} {r : ℕ → ℤ}
    (hr : Bounded E.V r) (hc : Consts L r) (htop : (L.top : ℤ) ≤ E.V)
    (hj : j < L.n) (h31 : r 31 = j) (h44 : r 44 = sg) (hsg : sg = 1 ∨ sg = -1)
    (hXt : TabAt r L.bN L.n L.m Xt) (hsmall : ∀ h < L.m, |Xt h j| ≤ 1) :
    Runs (Fits E.Bb) signLoop r
      (fun r' => Bounded E.V r' ∧ VecAt r' L.bA L.m (fun h => sg * Xt h j) ∧
        ∀ x, x ∉ [29, 37, 38, 39] → ¬ InReg x L.bA L.m → r' x = r x)
      (30 * (L.m + 1)) := by sorry
