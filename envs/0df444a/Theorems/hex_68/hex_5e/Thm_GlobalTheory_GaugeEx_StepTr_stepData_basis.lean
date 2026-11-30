-- Prove2me | Theorems.hex_68.hex_5e.Thm_GlobalTheory_GaugeEx_StepTr_stepData_basis
-- name    : GlobalTheory.GaugeEx.StepTr.stepData_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:08:31.267903+00:00
-- url     : https://prove2.me/theorems/685e3420-2823-512a-8e05-12718932e9f7
-- title:
--   Step Tr: step Data basis
-- statement:
--   The Step Tr construction uses the step Data basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L61-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L61-L94

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.GaugeEx.StepTr.stepData_basis (hσ : ∀ z, σ (σ z) = z) {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
    {x x₂ : Fin 1 → Fin (M + 1) → E} {a : F} {B B₂ : Matrix (Fin (M + 1)) (Fin M) E}
    {J' : Matrix (Fin M) (Fin M) E} (P : GL (Fin (M + 1)) E) (Q : GL (Fin M) E)
    (h : StepData σ J x a B J')
    (hx : (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E).mulVec (x₂ 0) = x 0)
    (hB : (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) * B₂ = B * (Q : Matrix (Fin M) (Fin M) E)) :
    StepData σ (Formalism.UG.cT (σ : E →+* E) (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) * J * P.val) x₂ a B₂
      (Formalism.UG.cT (σ : E →+* E) (Q : Matrix (Fin M) (Fin M) E) * J' * Q.val) := by sorry
