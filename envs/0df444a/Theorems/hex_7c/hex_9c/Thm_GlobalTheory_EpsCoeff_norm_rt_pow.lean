-- Prove2me | Theorems.hex_7c.hex_9c.Thm_GlobalTheory_EpsCoeff_norm_rt_pow
-- name    : GlobalTheory.EpsCoeff.norm_rt_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:48.142468+00:00
-- url     : https://prove2.me/theorems/7c9c483e-4280-5912-9e2d-ccba59147833
-- title:
--   Eps Coeff: norm rt pow
-- statement:
--   The Eps Coeff construction uses the norm rt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L129-L134

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKGal
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.EpsCoeff
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.EpsCoeff.norm_rt_pow (x : OCb l) (n : ℕ) :
    ‖(((rt x n).untilt : OC l) : ℂ_[l])‖ ^ (l ^ n) = ‖((x.untilt : OC l) : ℂ_[l])‖ := by sorry
