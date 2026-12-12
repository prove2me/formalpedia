-- Prove2me | Theorems.hex_73.hex_a8.Thm_GlobalTheory_DblLagrNondeg_symp_vmv
-- name    : GlobalTheory.DblLagrNondeg.symp_vmv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:54:17.13363+00:00
-- url     : https://prove2.me/theorems/73a863eb-6e57-53b8-a4e2-87156af6c7b6
-- title:
--   Dbl Lagr Nondeg: symp vmv
-- statement:
--   The Dbl Lagr Nondeg construction uses the symp vmv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L56-L62

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_05.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlane
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblLagrNondeg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblLagrNondeg.symp_vmv (σ : E →ₐ[F] E) {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α E) (JB : Matrix β β E)
    (p r : α → E) (q s : β → E) :
    symp (R := AF F) (cA σ) (-1) (incM F JA) (incM F JB) (incM F (Matrix.vecMulVec p q))
        (incM F (Matrix.vecMulVec r s)) =
      -algebraMap F (AF F) (Algebra.trace F E
        ((p ⬝ᵥ JA *ᵥ fun k => σ (r k)) * (q ⬝ᵥ JB *ᵥ fun l => σ (s l)))) := by sorry
