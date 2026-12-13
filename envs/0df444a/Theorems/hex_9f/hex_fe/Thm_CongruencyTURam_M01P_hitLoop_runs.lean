-- Prove2me | Theorems.hex_9f.hex_fe.Thm_CongruencyTURam_M01P_hitLoop_runs
-- name    : CongruencyTURam.M01P.hitLoop_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T13:29:39.52829+00:00
-- url     : https://prove2.me/theorems/9ffeb1d4-eebc-5be5-855f-8be0ab94894d
-- title:
--   Integer RAM residual update and direction output of the Lemma 7 outer step
-- statement:
--   **Setting.** The integer RAM of `CongruencyTU_Machine` acts on a register file $r:\mathbb N\to\mathbb Z$; programs are statements of the structured language `Stmt` of `CongruencyTU_RamToolkit`. For an invariant $\mathrm{Inv}$, a statement $S$, a register file $r$, a postcondition $P$ and a budget $c$, $\mathrm{Runs}(\mathrm{Inv},S,r,P,c)$ means that $S$ started in $r$ terminates in a register file $r'$ with $P(r')$ after at most $c$ executed instructions, and every intermediate register file satisfies $\mathrm{Inv}$. Throughout, $\mathrm{Inv}=\mathrm{Fits}(B_b)$: every register is smaller than $2^{B_b}$ in absolute value.
--
--   An environment $E$ supplies the value bound $V$ and the bit bound $B_b$. A layout $L$ supplies $k$, $n$, $m=k+n$ and disjoint memory regions with bases $b_M,b_N,b_R,b_W,b_V,b_A,b_{Row},b_{Col},b_{Out}$, all below $\mathrm{top}$. $\mathrm{Consts}(L,r)$ says that registers $2,\dots,24$ and $47$ hold the layout constants (for example $r(11)=n$, $r(13)=n-1$, $r(14)=m-1$). $\mathrm{Bounded}(V,r)$ means $|r(x)|\le V$ for every $x$. $\mathrm{TabAt}(r,b,n,m,X)$ means $r(b+hn+l)=X_{h,l}$ for $h<m$, $l<n$ (row-major storage). $\mathrm{VecAt}(r,b,\ell,u)$ means $r(b+i)=u_i$ for $i<\ell$, and $\mathrm{InReg}(x,b,\ell)$ means $b\le x<b+\ell$.
--
--   Assume $\mathrm{Bounded}(V,r)$, $\mathrm{Consts}(L,r)$ and $\mathrm{top}\le V$. Let $t=r(27)<n$, $\eta=r(43)$, a residual $u$ of length $n$ be stored at $b_R$ and a vector $a$ of length $m$ at $b_A$. Suppose $|u_l-\eta\,a_{k+l}|\le V$ and $|\eta\,a_{k+l}|\le V$ for $l<n$.
--
--   Then `hitLoop` terminates within $30(n+1)$ instructions in a register file bounded by $V$ that stores the new residual $u_l-\eta\,a_{k+l}$ $(l<n)$ at $b_R$ and the direction $(a_{k+l})_{l<n}$ as output row $t$ at $b_{Out}+tn$. It changes no cell other than registers $30,37,\dots,41$ and these two regions.
--
--   This is one of the correctness lemmas for the integer RAM implementation of the Lemma 7 reference algorithm; together they prove `CongruencyTU.lemma_7_ram`.
-- source:
--   Auxiliary RAM-verification lemma for the formalization of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3, Lemma 7 (p. 5). Original to this Lean development: it states the correctness of one part of the integer RAM program that implements the reference algorithm `outF` of the published definition `CongruencyTU_Lemma7Flat`. Lean source: Lean/Ram/M01Kernels.lean, declaration `hitLoop_runs`.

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

theorem CongruencyTURam.M01P.hitLoop_runs (E : Env) (L : Lay) {u a : Vc} {hh : ℤ} {t : ℕ} {r : ℕ → ℤ}
    (hr : Bounded E.V r) (hc : Consts L r) (htop : (L.top : ℤ) ≤ E.V)
    (ht : t < L.n) (h27 : r 27 = t) (h43 : r 43 = hh)
    (hu : VecAt r L.bR L.n u) (ha : VecAt r L.bA L.m a)
    (hb1 : ∀ l < L.n, |u l - hh * a (L.k + l)| ≤ E.V) (hb2 : ∀ l < L.n, |hh * a (L.k + l)| ≤ E.V) :
    Runs (Fits E.Bb) hitLoop r
      (fun r' => Bounded E.V r' ∧ VecAt r' L.bR L.n (fun l => u l - hh * a (L.k + l)) ∧
        VecAt r' (L.bOut + t * L.n) L.n (fun l => a (L.k + l)) ∧
        ∀ x, x ∉ [30, 37, 38, 39, 40, 41] → ¬ InReg x L.bR L.n →
          ¬ InReg x (L.bOut + t * L.n) L.n → r' x = r x)
      (30 * (L.n + 1)) := by sorry
