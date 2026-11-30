-- Prove2me | Theorems.hex_97.hex_b0.Thm_GlobalTheory_ThetaCompare_thetaCharOff_congr
-- name    : GlobalTheory.ThetaCompare.thetaCharOff_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:17:45.188848+00:00
-- url     : https://prove2.me/theorems/97b07588-a7af-4b2a-ad95-ed17a3d9be8d
-- title:
--   Theta Compare: theta Char Off congr
-- statement:
--   The Theta Compare construction uses the theta Char Off congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L140-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CharEqOfThetaCharEqMul.lean#L140-L151

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.ThetaCompare
variable {g : ℕ}

theorem GlobalTheory.ThetaCompare.thetaCharOff_congr {S : Finset (Fin g)} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {a : Fin g → ℂ}
    (ha : ∀ k ∈ S, a k = 0) (hτ : ∀ k ∉ S, ∀ i, τ i k = τ' i k) (b z : Fin g → ℂ) :
    thetaCharOff S τ a b z = thetaCharOff S τ' a b z := by sorry
