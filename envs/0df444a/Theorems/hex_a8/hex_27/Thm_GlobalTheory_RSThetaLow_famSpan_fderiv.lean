-- Prove2me | Theorems.hex_a8.hex_27.Thm_GlobalTheory_RSThetaLow_famSpan_fderiv
-- name    : GlobalTheory.RSThetaLow.famSpan_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:40:35.902272+00:00
-- url     : https://prove2.me/theorems/a827f5d7-ce21-5abb-9751-1b02f3de3455
-- title:
--   RSTheta Low: fam Span fderiv
-- statement:
--   The RSTheta Low construction uses the fam Span fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L224-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegrableInfMeasure.lean#L224-L262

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

theorem GlobalTheory.RSThetaLow.famSpan_fderiv {ι : Type} {ℓ : Fin a} {S S' : Submodule ℂ (Sm E a)} {g : ι → GA E a}
    (hS : ∀ X, ∀ F ∈ S, lie E a X F ∈ S) (hS' : ∀ X, ∀ F ∈ S', lie E a X F ∈ S') : ∀ f ∈ famSpan ℓ S S' g,
      (∀ i, Differentiable ℝ (f i)) ∧ ∀ v, (fun i y => fderiv ℝ (f i) y v) ∈ famSpan ℓ S S' g := by sorry
