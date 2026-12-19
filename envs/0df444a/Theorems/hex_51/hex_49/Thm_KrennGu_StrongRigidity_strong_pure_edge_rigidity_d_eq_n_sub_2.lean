-- Prove2me | Theorems.hex_51.hex_49.Thm_KrennGu_StrongRigidity_strong_pure_edge_rigidity_d_eq_n_sub_2
-- name    : KrennGu.StrongRigidity.strong_pure_edge_rigidity_d_eq_n_sub_2
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:33:35.545492+00:00
-- url     : https://prove2.me/theorems/51492e54-477b-57f5-b7dd-04d10f04dd1a
-- title:
--   Pure-edge rigidity at $D=N-2$ with the coefficient identity
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be an infinite field, $N\ge6$, $D=N-2$, and let $W$ solve $\mathcal E(N,D)$. Then every vertex $u$ has locked neighbours $v_c$ (one for each colour $c$), a remaining neighbour $w$, and an active colour set $S\subseteq\{0,\dots,D-1\}$ with the following properties.
--
--   1. $|S|\le2$, the $v_c$ are distinct, and $w\ne u$ is none of the $v_c$.
--   2. $W_{uv_c}^{ja}=0$ for $a\ne c$, and $W_{uv_c}^{jc}\ne0$ for some $j$.
--   3. If $c\notin S$, the edge $uv_c$ is pure of colour $c$: its only nonzero weight is $W_{uv_c}^{cc}$.
--   4. If $|S|=2$, then $W_{uw}^{jk}=0$ unless $j,k\in S$, and $W_{uv_c}^{jc}=0$ for $c\in S$, $j\notin S$.
--   5. If all weights on $uw$ vanish, then $S=\varnothing$.
--   6. For every $c\in S$ there are nonzero $P,C\in F$ and a vector $q$ such that for all $j,k$
--   $$W_{uw}^{jk}P+W_{uv_c}^{jc}q_k=\begin{cases}C&j=k=c,\\0&\text{otherwise.}\end{cases}$$
--
--   Property 6 records that the rank-one correction uses the actual locked column, which later incidence bounds need.
-- source:
--   Krenn--Gu formalization notes (November 2026), work_d_n_sub_2/lean_structural, strengthened Theorem B. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem

open KrennGu
set_option autoImplicit false

theorem KrennGu.StrongRigidity.strong_pure_edge_rigidity_d_eq_n_sub_2 {F : Type*} [Field F] [Infinite F] {N : ℕ} (hN : 6 ≤ N)
    (W : WeightsN N (N - 2) F) (hW : EqSystemN N (N - 2) W) :
    ∀ u : Fin N, ∃ (v_of : Fin (N - 2) ↪ {v : Fin N // v ≠ u})
      (w : Fin N) (_hw_ne : w ≠ u) (_hw_disj : ∀ c, (v_of c).1 ≠ w)
      (S_act : Finset (Fin (N - 2))),
      S_act.card ≤ 2 ∧
      (∀ c : Fin (N - 2), (∀ j a : Fin (N - 2), a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin (N - 2), W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (∀ c : Fin (N - 2), c ∉ S_act →
        (∀ j a : Fin (N - 2), (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
        W (mkEdge u (v_of c).1 c c) ≠ 0) ∧
      (S_act.card = 2 → ∀ j k : Fin (N - 2), (j ∉ S_act ∨ k ∉ S_act) → W (mkEdge u w j k) = 0) ∧
      (S_act.card = 2 → ∀ c ∈ S_act, ∀ j : Fin (N - 2), j ∉ S_act → W (mkEdge u (v_of c).1 j c) = 0) ∧
      ((∀ j k : Fin (N - 2), W (mkEdge u w j k) = 0) → S_act = ∅) ∧
      (∀ c ∈ S_act, ∃ (P C : F), P ≠ 0 ∧ C ≠ 0 ∧
        ∃ q : Fin (N - 2) → F, ∀ j k : Fin (N - 2),
          W (mkEdge u w j k) * P + W (mkEdge u (v_of c).1 j c) * q k =
            if j = c ∧ k = c then C else 0) := by sorry
