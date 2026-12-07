-- Prove2me | Theorems.hex_c3.hex_82.Thm_GlobalTheory_EpsCoeff_xin_dvd
-- name    : GlobalTheory.EpsCoeff.xin_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:52.350614+00:00
-- url     : https://prove2.me/theorems/c382a9ab-a879-5c4f-affa-86b9c2f86a6f
-- title:
--   Eps Coeff: xin dvd
-- statement:
--   The Eps Coeff construction uses the xin dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing.lean#L72-L78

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

theorem GlobalTheory.EpsCoeff.xin_dvd (ε : OCb l) (hε : GlobalTheory.MemLoc.IsEps ε) (n : ℕ) (b : Ainf l)
    (hb : Per.θ l ((⇑(WittVector.frobenius : Ainf l →+* Ainf l))^[n] b) = 0) : xin ε n ∣ b := by sorry
