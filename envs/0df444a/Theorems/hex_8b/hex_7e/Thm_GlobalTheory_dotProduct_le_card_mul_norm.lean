-- Prove2me | Theorems.hex_8b.hex_7e.Thm_GlobalTheory_dotProduct_le_card_mul_norm
-- name    : GlobalTheory.dotProduct_le_card_mul_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:45:13.608153+00:00
-- url     : https://prove2.me/theorems/8b7ea70a-d626-5766-9d02-33999162d068
-- title:
--   Global Theory: dot Product le card mul norm
-- statement:
--   The Global Theory construction uses the dot Product le card mul norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPeriodLowerBound.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormPeriodLowerBound.lean#L24-L32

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

theorem GlobalTheory.dotProduct_le_card_mul_norm {g : ℕ} (v x : Fin g → ℝ) :
    v ⬝ᵥ x ≤ (g : ℝ) * ‖v‖ * ‖x‖ := by sorry
