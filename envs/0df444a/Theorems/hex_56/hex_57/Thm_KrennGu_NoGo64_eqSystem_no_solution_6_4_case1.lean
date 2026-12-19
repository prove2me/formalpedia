-- Prove2me | Theorems.hex_56.hex_57.Thm_KrennGu_NoGo64_eqSystem_no_solution_6_4_case1
-- name    : KrennGu.NoGo64.eqSystem_no_solution_6_4_case1
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T21:33:30.028975+00:00
-- url     : https://prove2.me/theorems/5657f3f8-4870-5d54-a7ab-4abf69d5ef7a
-- title:
--   The all-two-active case of $(N,D)=(6,4)$ is impossible
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be a field, $N=6$, $D=4$, and let $W$ solve $\mathcal E(6,4)$. It is impossible that every vertex $u$ has locked neighbours $v_c$ (one for each colour $c$), a remaining neighbour $w$, and an active colour set $S\subseteq\{0,\dots,D-1\}$ with the following properties.
--
--   1. $|S|\le2$, the $v_c$ are distinct, and $w\ne u$ is none of the $v_c$.
--   2. $W_{uv_c}^{ja}=0$ for $a\ne c$, and $W_{uv_c}^{jc}\ne0$ for some $j$.
--   3. If $c\notin S$, the edge $uv_c$ is pure of colour $c$: its only nonzero weight is $W_{uv_c}^{cc}$.
--   4. If $|S|=2$, then $W_{uw}^{jk}=0$ unless $j,k\in S$, and $W_{uv_c}^{jc}=0$ for $c\in S$, $j\notin S$.
--   5. If all weights on $uw$ vanish, then $S=\varnothing$.
--   6. In addition, $|S|=2$ or all weights on $uw$ vanish.
--
--   Writing $S(u)$ for the active set at $u$, the excluded situation is
--
--   $$\forall u:\quad |S(u)|=2\ \text{ or }\ W_{uw(u)}=0 .$$
--
--   This is Case 1 of a two-case argument for $(6,4)$. It does not cover solutions in which some vertex has $|S(u)|\le1$ and a nonzero unlocked edge.
--
--   **Relation to earlier work.** Over $\mathbb C$, the nonexistence of solutions for all even $N\ge6$ and $D\ge3$ was formalized earlier by Rishi Rajasekaran (https://github.com/rrajasek95/krenn-conjecture). The present statement has an independent proof and is not claimed as the first resolution of those cases.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_6_4_NO_GO.md, Case 1 via Theorem B. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.NoGo64.eqSystem_no_solution_6_4_case1 {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (hB : ∀ u : Fin 6, ∃ (v_of : Fin 4 ↪ {v : Fin 6 // v ≠ u})
      (w : Fin 6) (_hw_ne : w ≠ u) (_hw_disj : ∀ c, (v_of c).1 ≠ w)
      (S_act : Finset (Fin 4)),
      S_act.card ≤ 2 ∧
      (∀ c : Fin 4, (∀ j a : Fin 4, a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin 4, W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (∀ c : Fin 4, c ∉ S_act →
        (∀ j a : Fin 4, (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
        W (mkEdge u (v_of c).1 c c) ≠ 0) ∧
      (S_act.card = 2 → ∀ j k : Fin 4, (j ∉ S_act ∨ k ∉ S_act) → W (mkEdge u w j k) = 0) ∧
      (S_act.card = 2 → ∀ c ∈ S_act, ∀ j : Fin 4, j ∉ S_act → W (mkEdge u (v_of c).1 j c) = 0) ∧
      ((∀ j k : Fin 4, W (mkEdge u w j k) = 0) → S_act = ∅) ∧
      (S_act.card = 2 ∨ ∀ j k : Fin 4, W (mkEdge u w j k) = 0)) :
    False := by sorry
