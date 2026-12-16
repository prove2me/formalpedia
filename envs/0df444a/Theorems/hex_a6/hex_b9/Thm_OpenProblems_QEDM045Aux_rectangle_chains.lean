-- Prove2me | Theorems.hex_a6.hex_b9.Thm_OpenProblems_QEDM045Aux_rectangle_chains
-- name    : OpenProblems.QEDM045Aux.rectangle_chains
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:24:15.281523+00:00
-- url     : https://prove2.me/theorems/a6b9aaaa-bf48-56ec-ab9d-762d006457df
-- title:
--   Symmetric ABC flow: finite transverse rectangle chains
-- statement:
--   Construct two finite chains of transverse rectangles for the symmetric ABC flow, with return-time spread at most 0.002. A base B inside the fundamental box admits a path across it in horizontal coordinate u. For each label i there is a chain of rectangles Q with continuous horizontal coordinates V. The entrance rectangles are compact with no intersection modulo periods at times from 0 to 0.01, except for the same label at time zero.
--
--   At the entrance, opposite sides of B bracket the two horizontal levels of the entrance rectangle, and its intervening strip belongs to that rectangle. For each step there is a continuous map on the current rectangle along the flow, with times between successive differences of the lower and upper time budgets. On the two vertical faces its next horizontal coordinate is at most −1 and at least 1 respectively. Wherever the new horizontal coordinate lies between these levels the image belongs to the next rectangle. The last rectangle projects back into B by a period translation preserving the horizontal coordinate. The formal statement gives the exact conditions.
--
--   A candidate uses 128 and 960 steps, windings (2,−2,2) and (13,−15,15), and lower flight times 31.655 and 238.168. Independent formal verification of the finite bounds is open. This criterion requires no infinite coding or prior entropy bound.
-- source:
--   Proposed sufficient geometric condition for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. Existence of these strips is open.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux

open OpenProblems.QEDM045

theorem rectangle_chains (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (B : Set R3) (u : R3 → ℝ) (Q : Bool → ℕ → Set R3)
      (V : Bool → ℕ → R3 → ℝ) (n : Bool → ℕ)
      (m : Bool → Fin 3 → ℤ) (L : Bool → ℝ) (lo hi : Bool → ℕ → ℝ),
      (∀ x ∈ B, InBox x) ∧
      (∃ γ : ℝ → R3, ContinuousOn γ (Set.Icc (-1) 1) ∧
        Set.MapsTo γ (Set.Icc (-1) 1) B ∧ u (γ (-1)) = -1 ∧ u (γ 1) = 1) ∧
      (∀ i, IsCompact (Q i 0)) ∧
      (∀ i j, ∀ x ∈ Q i 0, ∀ y ∈ Q j 0, ∀ t ∈ Set.Icc (0 : ℝ) (1/100),
        torusDist (Φ t x) y = 0 → i = j ∧ t = 0) ∧
      (∀ i, 0 < L i ∧ L i + 1/500 ≤ 239 ∧
        L i ≤ lo i (n i) ∧ hi i (n i) ≤ L i + 1/500 ∧ lo i 0 = 0 ∧ hi i 0 = 0) ∧
      (∀ i k, Continuous (V i k)) ∧
      (∀ i, ∀ x ∈ B, (u x = -1 → V i 0 x ≤ -1) ∧ (u x = 1 → 1 ≤ V i 0 x) ∧
        (|V i 0 x| ≤ 1 → x ∈ Q i 0)) ∧
      (∀ i, ∀ x ∈ Q i (n i),
        let y : R3 := fun k => x k - (m i k : ℝ) * (2 * Real.pi)
        y ∈ B ∧ u y = V i (n i) x) ∧
      (∀ i, ∀ k < n i, ∃ F : R3 → R3, ContinuousOn F (Q i k) ∧
        ∀ x ∈ Q i k, (V i k x = -1 → V i (k+1) (F x) ≤ -1) ∧
          (V i k x = 1 → 1 ≤ V i (k+1) (F x)) ∧
          (|V i (k+1) (F x)| ≤ 1 → F x ∈ Q i (k+1)) ∧
          ∃ t ∈ Set.Icc (lo i (k+1) - lo i k) (hi i (k+1) - hi i k), Φ t x = F x) := by sorry

end OpenProblems.QEDM045Aux
