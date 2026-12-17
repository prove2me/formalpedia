-- Prove2me | Theorems.hex_67.hex_62.Thm_GlobalTheory_norm_mulVec_le_of_abs_le
-- name    : GlobalTheory.norm_mulVec_le_of_abs_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:46:09.858168+00:00
-- url     : https://prove2.me/theorems/67625f8d-a118-5cb8-b29a-be26362268bc
-- title:
--   Global Theory: norm mul Vec le of abs le
-- statement:
--   The Global Theory construction uses the norm mul Vec le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPeriodLowerBound.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPeriodLowerBound.lean#L8-L22

import Mathlib
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsPeriodMatrixHermitian
import Definitions.hex_e0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPeriodLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.norm_mulVec_le_of_abs_le {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (Λ : ℝ)
    (hY : ∀ i j, |Y i j| ≤ Λ) (v : Fin g → ℝ) : ‖Y *ᵥ v‖ ≤ (g : ℝ) * Λ * ‖v‖ := by sorry
