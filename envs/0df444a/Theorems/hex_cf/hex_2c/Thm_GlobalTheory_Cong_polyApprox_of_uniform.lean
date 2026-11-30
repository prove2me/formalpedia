-- Prove2me | Theorems.hex_cf.hex_2c.Thm_GlobalTheory_Cong_polyApprox_of_uniform
-- name    : GlobalTheory.Cong.polyApprox_of_uniform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:59.298956+00:00
-- url     : https://prove2.me/theorems/cf2c15c4-b609-5451-8e8e-5172e9fdeb78
-- title:
--   Cong: poly Approx of uniform
-- statement:
--   The Cong construction uses the poly Approx of uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L52-L56

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
variable [NormOneClass k] [IsUltrametricDist k]

theorem GlobalTheory.Cong.polyApprox_of_uniform {J : Type} {θ : J → k} {S : Set (J → k)} (hθ : ∀ j, ‖θ j‖ ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ η ∈ S, (∀ j, ‖η j‖ ≤ 1) ∧ ∀ j, ‖θ j - η j‖ ≤ ε) : PolyApprox θ S := by sorry
