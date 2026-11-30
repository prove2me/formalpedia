-- Prove2me | Theorems.hex_a7.hex_51.Thm_GlobalTheory_GaugeEx_StepTr_isHermND_basis
-- name    : GlobalTheory.GaugeEx.StepTr.isHermND_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:08:30.375972+00:00
-- url     : https://prove2.me/theorems/a75172a2-55a9-52f7-a4e6-c4795e55c27a
-- title:
--   Step Tr: is Herm ND basis
-- statement:
--   The Step Tr construction uses the is Herm ND basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L36-L53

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

theorem GlobalTheory.GaugeEx.StepTr.isHermND_basis (hσ : ∀ z, σ (σ z) = z) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsHermND σ J) (P : GL (Fin n) E) :
    IsHermND σ (Formalism.UG.cT (σ : E →+* E) (P : Matrix (Fin n) (Fin n) E) * J * P.val) := by sorry
