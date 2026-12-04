-- Prove2me | Theorems.hex_54.hex_e7.Thm_GlobalTheory_Hk3_SkewLift_cT_cT
-- name    : GlobalTheory.Hk3.SkewLift.cT_cT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:29:46.305566+00:00
-- url     : https://prove2.me/theorems/54e70d35-5d1c-5648-9871-64b4a655cd4d
-- title:
--   Skew Lift: c T c T
-- statement:
--   The Skew Lift construction uses the c T c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L14-L16

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
import Definitions.hex_20.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralSkewHermitianLiftModUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SkewLift
open GlobalTheory.Hk3.CayleyPhase GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.SkewLift.cT_cT (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) {a b : Type} (M : Matrix a b L) :
    Formalism.UG.cT σ (Formalism.UG.cT σ M) = M := by sorry
