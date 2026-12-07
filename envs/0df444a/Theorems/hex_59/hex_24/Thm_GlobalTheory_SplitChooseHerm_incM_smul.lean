-- Prove2me | Theorems.hex_59.hex_24.Thm_GlobalTheory_SplitChooseHerm_incM_smul
-- name    : GlobalTheory.SplitChooseHerm.incM_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:30.718231+00:00
-- url     : https://prove2.me/theorems/5924950a-d2ab-5b40-a13b-f5e4ad15937b
-- title:
--   Split Choose Herm: inc M smul
-- statement:
--   The Split Choose Herm construction uses the inc M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdmissibleUnipotentSplitPlaceHermitian.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdmissibleUnipotentSplitPlaceHermitian.lean#L27-L30

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualPairIsUnitDetBlocksStatement
import Definitions.hex_51.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceBigCellExistsAdmissibleInverseStatement
import Definitions.hex_51.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSelfDualLatticeSplitPlaceDictionaryStatement
import Definitions.hex_85.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCmSkewElementUnitAtFinitePlaceStatement
import Definitions.hex_78.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleUnipotentSplitPlaceHermitian
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitChooseHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitChooseHerm.incM_smul {d : ℕ} (δ : E) (J : Matrix (Fin d) (Fin d) E) :
    incM F (δ • J) = inclR (F := F) (AF F) δ • incM F J := by sorry
