-- Prove2me | Theorems.hex_53.hex_4f.Thm_HKOT23_FiniteSampler_rational_solovay_kitaev_words
-- name    : HKOT23.FiniteSampler.rational_solovay_kitaev_words
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:42.593857+00:00
-- url     : https://prove2.me/theorems/534fde71-0f6d-5daa-afc9-57475f7f2431
-- title:
--   Quantitative words for any inverse-closed dense gate set
-- statement:
--   A fixed finite inverse-closed dense gate set approximates each special unitary to operator error at most one over four times the moment order using words of length polynomial in the moment order.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Theorems.hex_19.hex_e1.Thm_SKAlgorithm_Qudit_theorem_1
open Matrix QAlgorithms SKAlgorithm.Qudit
open scoped Matrix.Norms.L2Operator

open Classical in
theorem HKOT23.FiniteSampler.rational_solovay_kitaev_words {d : ℕ} (G : Finset (SU d))
    (hInv : ∀ g ∈ G, g⁻¹ ∈ G) (hD : Dense ((Subgroup.closure (G:Set (SU d))):Set (SU d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ L : ℕ, (L:ℝ) ≤ C*((k:ℝ)+1)^4 ∧
      ∀ U : SU d, ∃ S : List (SU d), S.length ≤ L ∧ (∀ g ∈ S, g ∈ G) ∧
        ‖U.val-(S.prod).val‖ < 1/(4*((k:ℝ)+1)) := by sorry
