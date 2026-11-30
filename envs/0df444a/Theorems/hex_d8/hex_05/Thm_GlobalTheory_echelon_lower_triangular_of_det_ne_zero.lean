-- Prove2me | Theorems.hex_d8.hex_05.Thm_GlobalTheory_echelon_lower_triangular_of_det_ne_zero
-- name    : GlobalTheory.echelon_lower_triangular_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:17.430084+00:00
-- url     : https://prove2.me/theorems/d805e43b-17c4-4801-8463-592ded683d4f
-- title:
--   Global Theory: echelon lower triangular of det ne zero
-- statement:
--   The Global Theory construction uses the echelon lower triangular of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EchelonLowerTriangularOfIsUnit.lean#L7-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EchelonLowerTriangularOfIsUnit.lean#L7-L104

import Mathlib
import Definitions.hex_db.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.echelon_lower_triangular_of_det_ne_zero {K : Type} [Field K] : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) K),
    M.det ≠ 0 →
    ∃ (g : Matrix (Fin m) (Fin m) K) (s : Fin (m.choose 2) → K), g.det ≠ 0 ∧
      g.transpose.BlockTriangular id ∧
      ∀ i j, (g * M) i j = 0 ∨ (g * M) i j = 1 ∨ (g * M) i j ∈ Set.range s := by sorry
