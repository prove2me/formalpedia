-- Prove2me | Theorems.hex_6f.hex_d0.Thm_GlobalTheory_RSThetaLow_rsHat_eq
-- name    : GlobalTheory.RSThetaLow.rsHat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:30:12.770142+00:00
-- url     : https://prove2.me/theorems/6fd0daae-534f-5578-a545-39a8e3ad35d3
-- title:
--   RSTheta Low: rs Hat eq
-- statement:
--   The RSTheta Low construction uses the rs Hat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumRsPsiEqTsumNeZero.lean#L49-L54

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

theorem GlobalTheory.RSThetaLow.rsHat_eq (F F' : Sm E a) (hΦ : IsTest (rowSet E ℓ) Φ) (g : GA E a) (y : Fin a → Ad E) :
    rsHat ℓ F.1 F'.1 Φ J η g y =
      infFourier (rsInf ℓ F.1 F'.1 Φ g) (fun i => pInf E (y i)) * (finiteAdelicChar E (∑ i, η i * pFin E (y i)) : ℂ) *
        (latt a (traceDualIdeal E J)).indicator 1 (fun i => pFin E (y i)) *
        ((finiteMeasurePi E (latt a J)).toReal : ℂ) := by sorry
