-- Prove2me | Theorems.hex_81.hex_ed.Thm_CongruencyTURam_M01P_matvec_runs
-- name    : CongruencyTURam.M01P.matvec_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T13:29:25.593811+00:00
-- url     : https://prove2.me/theorems/81ed0c24-fd84-5221-923c-64f39ae2f9aa
-- title:
--   Integer RAM matrix–vector product kernel: correctness, frame and cost
-- statement:
--   **Setting.** The integer RAM of `CongruencyTU_Machine` acts on a register file $r:\mathbb N\to\mathbb Z$; programs are statements of the structured language `Stmt` of `CongruencyTU_RamToolkit`. For an invariant $\mathrm{Inv}$, a statement $S$, a register file $r$, a postcondition $P$ and a budget $c$, $\mathrm{Runs}(\mathrm{Inv},S,r,P,c)$ means that $S$ started in $r$ terminates in a register file $r'$ with $P(r')$ after at most $c$ executed instructions, and every intermediate register file satisfies $\mathrm{Inv}$. Throughout, $\mathrm{Inv}=\mathrm{Fits}(B_b)$: every register is smaller than $2^{B_b}$ in absolute value.
--
--   An environment $E$ supplies the value bound $V$ and the bit bound $B_b$. A layout $L$ supplies $k$, $n$, $m=k+n$ and disjoint memory regions with bases $b_M,b_N,b_R,b_W,b_V,b_A,b_{Row},b_{Col},b_{Out}$, all below $\mathrm{top}$. $\mathrm{Consts}(L,r)$ says that registers $2,\dots,24$ and $47$ hold the layout constants (for example $r(11)=n$, $r(13)=n-1$, $r(14)=m-1$). $\mathrm{Bounded}(V,r)$ means $|r(x)|\le V$ for every $x$. $\mathrm{TabAt}(r,b,n,m,X)$ means $r(b+hn+l)=X_{h,l}$ for $h<m$, $l<n$ (row-major storage). $\mathrm{VecAt}(r,b,\ell,u)$ means $r(b+i)=u_i$ for $i<\ell$, and $\mathrm{InReg}(x,b,\ell)$ means $b\le x<b+\ell$.
--
--   Assume $\mathrm{Bounded}(V,r)$, $\mathrm{Consts}(L,r)$ and $\mathrm{top}\le V$. Let $X<29$ and $W<29$ be registers holding the base addresses $b_X=r(X)$ and $b_W=r(W)$, where $b_M\le b_X$, $b_X+mn\le b_R$, $b_R+n\le b_W$ and $b_W+m\le\mathrm{top}$. Let an $m\times n$ table $A$ with $|A_{h,l}|\le1$ be stored at $b_X$ and a vector $u$ of length $n$ at $b_R$. Suppose every partial dot product satisfies $\bigl|\sum_{l'<l}A_{h,l'}u_{l'}\bigr|\le V$ for $h<m$, $l\le n$.
--
--   Then `matvec X W` terminates within $40(m+1)(n+1)$ instructions in a register file bounded by $V$ that stores at $b_W$ the vector
--   $$w_h=\sum_{l=0}^{n-1}A_{h,l}\,u_l\qquad(0\le h<m).$$
--   It changes no cell other than the scratch registers $29,30,34,37,38,39,40$ and the output region $[b_W,b_W+m)$.
--
--   This is one of the correctness lemmas for the integer RAM implementation of the Lemma 7 reference algorithm; together they prove `CongruencyTU.lemma_7_ram`.
-- source:
--   Auxiliary RAM-verification lemma for the formalization of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3, Lemma 7 (p. 5). Original to this Lean development: it states the correctness of one part of the integer RAM program that implements the reference algorithm `outF` of the published definition `CongruencyTU_Lemma7Flat`. Lean source: Lean/Ram/M01Kernels.lean, declaration `matvec_runs`.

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

theorem CongruencyTURam.M01P.matvec_runs (E : Env) (L : Lay) {X W bX bW : ℕ} {Xt : Tb} {u : Vc} {r : ℕ → ℤ}
    (hXr : X < 29) (hWr : W < 29)
    (hr : Bounded E.V r) (hc : Consts L r) (htop : (L.top : ℤ) ≤ E.V)
    (hbX : r X = bX) (hbW : r W = bW)
    (hlay : L.bM ≤ bX ∧ bX + L.m * L.n ≤ L.bR ∧ L.bR + L.n ≤ bW ∧ bW + L.m ≤ L.top)
    (hXt : TabAt r bX L.n L.m Xt) (hu : VecAt r L.bR L.n u)
    (hsmall : ∀ h < L.m, ∀ l < L.n, |Xt h l| ≤ 1)
    (hdot : ∀ h < L.m, ∀ l ≤ L.n, |dotP Xt u h l| ≤ E.V) :
    Runs (Fits E.Bb) (matvec X W) r
      (fun r' => Bounded E.V r' ∧ VecAt r' bW L.m (mv L.n Xt u) ∧
        ∀ x, x ∉ [29, 30, 34, 37, 38, 39, 40] → ¬ InReg x bW L.m → r' x = r x)
      (40 * (L.m + 1) * (L.n + 1)) := by sorry
