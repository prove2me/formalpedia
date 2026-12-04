-- Prove2me | Theorems.hex_98.hex_27.Thm_GlobalTheory_DetNorm_one_tmul_smul_eq_add_of_algebraMap_eq_add
-- name    : GlobalTheory.DetNorm.one_tmul_smul_eq_add_of_algebraMap_eq_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:14.572116+00:00
-- url     : https://prove2.me/theorems/9827c10f-25a7-5ef6-bd0f-cd260e38c77d
-- title:
--   Det Norm: one tmul smul eq add of algebra Map eq add
-- statement:
--   The Det Norm construction uses the one tmul smul eq add of algebra Map eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean#L128-L130

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}

theorem GlobalTheory.DetNorm.one_tmul_smul_eq_add_of_algebraMap_eq_add {F E A : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] (c : F) (x y : E) (a : A)
    (h : algebraMap F E c = x + y) : (1 : E) ⊗ₜ[F] (c • a) = x ⊗ₜ[F] a + y ⊗ₜ[F] a := by sorry
