-- Prove2me | Theorems.hex_d2.hex_77.Thm_GlobalTheory_RSThetaLow_fderiv_translate
-- name    : GlobalTheory.RSThetaLow.fderiv_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:09.520486+00:00
-- url     : https://prove2.me/theorems/d2775cdd-cfa0-50fa-a00c-4a4c72ebbae5
-- title:
--   RSTheta Low: fderiv translate
-- statement:
--   The RSTheta Low construction uses the fderiv translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L113-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L113-L130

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

theorem GlobalTheory.RSThetaLow.fderiv_translate (F : Sm E a) (g : GA E a) {ℓ : Fin a} {y : Fin a → Cinf E} (hy : y ∈ rowSet E ℓ)
    (v : Fin a → Cinf E) : fderiv ℝ (fun y => F.1 (g * (infGL E a (rowGL ℓ y))⁻¹)) y v =
      ∑ β, rowCoef ℓ v β y * (lie E a (Module.finBasis ℝ (Lie E a) β) F).1 (g * (infGL E a (rowGL ℓ y))⁻¹) := by sorry
