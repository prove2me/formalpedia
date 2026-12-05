-- Prove2me | Theorems.hex_9e.hex_b9.Thm_GlobalTheory_ThetaRatGen_hyp1
-- name    : GlobalTheory.ThetaRatGen.hyp1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:44:37.486702+00:00
-- url     : https://prove2.me/theorems/9eb944ba-93a8-56fb-bba8-132061da5f41
-- title:
--   Theta Rat Gen: hyp1
-- statement:
--   The Theta Rat Gen construction uses the hyp1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryRationalEqDiagonalFixersProduct.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryRationalEqDiagonalFixersProduct.lean#L29-L34

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFactorisationDoubledUnitaryGroup
import Definitions.hex_0c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCornerUnitOfRightInverseStatement
import Definitions.hex_b7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSkewDetUnitOfAvoidanceStatement
import Definitions.hex_83.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelUnipotentAntidiagonalCornerStatement
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEqDiagonalFixersProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaRatGen.hyp1 : ∀ ψ : Polynomial E, (∀ (Ω : Type) [Field Ω] (φ : E →+* Ω), φ 1 = 1 → ψ.map φ ≠ 0) →
    ∃ t : F, IsUnit ((1 : E) * ψ.eval (algebraMap F E t) + (1 - 1)) := by sorry
