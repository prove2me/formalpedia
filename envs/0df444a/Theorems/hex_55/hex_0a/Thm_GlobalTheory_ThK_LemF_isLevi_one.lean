-- Prove2me | Theorems.hex_55.hex_0a.Thm_GlobalTheory_ThK_LemF_isLevi_one
-- name    : GlobalTheory.ThK.LemF.isLevi_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:39:24.087962+00:00
-- url     : https://prove2.me/theorems/550a428b-b8be-5a75-a8c0-742ce68e644c
-- title:
--   Lem F: is Levi one
-- statement:
--   The Lem F construction uses the is Levi one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdCommOne.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdCommOne.lean#L36-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroLocalLawOfPrintsStatement
import Definitions.hex_b5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfPrintsStatement
import Definitions.hex_0c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfPrintsStatement
import Definitions.hex_d7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfPrintsStatement
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfPrintsStatement
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfPrintsStatement
import Definitions.hex_37.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfPrintsStatement
import Definitions.hex_57.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfPrintsStatement
import Definitions.hex_86.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceSecondOfPrintsStatement
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceFirstOfPrintsStatement
import Definitions.hex_38.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdCommOne
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_ThK_Check_isLevi_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.isLevi_one {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} (H' : Plane E d d₁) :
    IsLevi H' 1 (1 : UA σ W₁.J) (1 : UA σ W.J) := by sorry
