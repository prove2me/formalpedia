-- Prove2me | Theorems.hex_d1.hex_e4.Thm_GlobalTheory_DblLagrNondeg_sum_vmv
-- name    : GlobalTheory.DblLagrNondeg.sum_vmv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:59:25.261421+00:00
-- url     : https://prove2.me/theorems/d1e46317-87f9-5fa0-b0d4-1013e8968157
-- title:
--   Dbl Lagr Nondeg: sum vmv
-- statement:
--   The Dbl Lagr Nondeg construction uses the sum vmv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledCoordinates.lean#L34-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_05.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlane
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledCoordinates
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

theorem GlobalTheory.DblLagrNondeg.sum_vmv (σ : E →ₐ[F] E) {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α E) (JB : Matrix β β E)
    (p r : α → E) (q s : β → E) :
    ∑ i, ∑ j, ∑ k, ∑ l, Matrix.vecMulVec p q i j * JA i k * JB j l * σ (Matrix.vecMulVec r s k l) =
      (p ⬝ᵥ JA *ᵥ fun k => σ (r k)) * (q ⬝ᵥ JB *ᵥ fun l => σ (s l)) := by sorry
