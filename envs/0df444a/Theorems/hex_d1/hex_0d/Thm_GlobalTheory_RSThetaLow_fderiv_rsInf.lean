-- Prove2me | Theorems.hex_d1.hex_0d.Thm_GlobalTheory_RSThetaLow_fderiv_rsInf
-- name    : GlobalTheory.RSThetaLow.fderiv_rsInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:42:44.185531+00:00
-- url     : https://prove2.me/theorems/d10d0f7d-a14c-5894-89e6-5fa742c0257d
-- title:
--   RSTheta Low: fderiv rs Inf
-- statement:
--   The RSTheta Low construction uses the fderiv rs Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L141-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L141-L166

import Mathlib
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_fa.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableInfMeasure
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
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot Topology
open GlobalTheory GlobalTheory.RSThetaLow
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSThetaLow.fderiv_rsInf {ℓ : Fin a} (F F' : Sm E a) {Φ : (Fin a → Cinf E) → ℂ} (hΦ : IsTest (rowSet E ℓ) Φ) (g : GA E a)
    (y v : Fin a → Cinf E) : fderiv ℝ (rsInf ℓ F.1 F'.1 Φ g) y v =
      ∑ β, rsInf ℓ (lie E a (Module.finBasis ℝ (Lie E a) β) F).1 F'.1 (fun y => rowCoef ℓ v β y * Φ y) g y +
      ∑ β, rsInf ℓ F.1 (lie E a (Module.finBasis ℝ (Lie E a) β) F').1 (fun y => rowCoef ℓ v β y * Φ y) g y +
      rsInf ℓ F.1 F'.1 (fun y => fderiv ℝ Φ y v) g y := by sorry
