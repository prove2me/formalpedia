-- Prove2me | Theorems.hex_74.hex_2c.Thm_GlobalTheory_EpsCoeff_step
-- name    : GlobalTheory.EpsCoeff.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:48.379072+00:00
-- url     : https://prove2.me/theorems/742cf9ca-3564-5149-b733-a93e6842ac12
-- title:
--   Eps Coeff: step
-- statement:
--   The Eps Coeff construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L89-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L89-L113

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_FrobInt_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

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

theorem GlobalTheory.EpsCoeff.step (ε : OCb l) (hε : GlobalTheory.MemLoc.IsEps ε) (a : Ainf l)
    (ha : ∀ n : ℕ, Per.θ l ((⇑(WittVector.frobenius : Ainf l →+* Ainf l))^[n] a) = 0) (n : ℕ) :
    ∃ b c : Ainf l, a = c * b ∧
      (∀ m, n ≤ m → Per.θ l ((⇑(WittVector.frobenius : Ainf l →+* Ainf l))^[m] c) ≠ 0) ∧
      c.coeff 0 * (rt ε n - 1) = ε - 1 := by sorry
