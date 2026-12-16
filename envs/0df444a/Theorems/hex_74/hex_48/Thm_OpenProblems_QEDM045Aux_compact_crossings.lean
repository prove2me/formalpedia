-- Prove2me | Theorems.hex_74.hex_48.Thm_OpenProblems_QEDM045Aux_compact_crossings
-- name    : OpenProblems.QEDM045Aux.compact_crossings
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T16:55:59.580362+00:00
-- url     : https://prove2.me/theorems/74486154-c872-5e54-9f2f-e0f3fe75eeb6
-- title:
--   Symmetric ABC flow: compact crossings without short returns
-- statement:
--   For the symmetric ABC flow, find two compact subsets $S_0,S_1$ of a lifted transverse section (only compactness and the properties below are required), a family P of nonempty crossing sets in three-space, a positive integer T and real numbers $0\le W<D$ and $0<L_i\le T-W$ with the following properties.
--
--   * At least one member of P lies wholly in the fundamental box.
--   * For each $A\in P$ and either label i, there is $B\in P$ such that every point in B is reached in a time in $[L_i,L_i+W]$ from a point of A congruent modulo $2\pi\mathbb Z^3$ to a point of $S_i$. The time can depend on the point.
--   * For $x\in S_i$, $y\in S_j$ and $0\le t\le D$, if $\Phi_t x$ is congruent to y modulo $2\pi\mathbb Z^3$, then $i=j$ and $t=0$.
--
--   The last condition excludes exact short returns to the union and overlapping labels on the torus. The branch flight times may have different centers. This is a conjectural geometric criterion, with no symbolic coding or quantitative separation assumed.
-- source:
--   Proposed sufficient geometric condition for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. Existence of these strips is open.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux

open OpenProblems.QEDM045

theorem compact_crossings (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (D W : ℝ) (L : Bool → ℝ) (S : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 ≤ W ∧ W < D ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A,
        (∃ p ∈ S i, ∃ m : Fin 3 → ℤ, ∀ k, x k = p k + (m k : ℝ) * (2 * Real.pi)) ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i, IsCompact (S i)) ∧
      (∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
        torusDist (Φ t x) y = 0 → i = j ∧ t = 0) := by sorry

end OpenProblems.QEDM045Aux
