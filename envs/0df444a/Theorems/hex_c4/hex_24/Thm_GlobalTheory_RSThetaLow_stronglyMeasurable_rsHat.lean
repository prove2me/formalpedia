-- Prove2me | Theorems.hex_c4.hex_24.Thm_GlobalTheory_RSThetaLow_stronglyMeasurable_rsHat
-- name    : GlobalTheory.RSThetaLow.stronglyMeasurable_rsHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:27:35.729076+00:00
-- url     : https://prove2.me/theorems/c4242126-c9ec-5b3f-9a92-ae191d3c7755
-- title:
--   RSTheta Low: strongly Measurable rs Hat
-- statement:
--   The RSTheta Low construction uses the strongly Measurable rs Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L56-L77

import Mathlib
import Definitions.hex_fa.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableInfMeasure
import Definitions.hex_65.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomainStatement
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamilyStatement
import Definitions.hex_a2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNonzeroRationalVectorLeShortestVectorStatement
import Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOneStatement
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology GroundTheory.Automorphic.GJMatrix
open GlobalTheory GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ℓ : Fin a} {Φ : (Fin a → Cinf E) → ℂ} (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin a → Af E)

theorem GlobalTheory.RSThetaLow.stronglyMeasurable_rsHat {F F' : Sm E a} (h : Continuous F.1) (h' : Continuous F'.1)
    (hΦ : IsTest (rowSet E ℓ) Φ) {y : GA E a → Fin a → Ad E} (hy : Continuous y) :
    StronglyMeasurable fun g => rsHat ℓ F.1 F'.1 Φ J η g (y g) := by sorry
