-- Prove2me | Theorems.hex_91.hex_a7.Thm_GlobalTheory_WeilLinA_one_mem_UAt
-- name    : GlobalTheory.WeilLinA.one_mem_UAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:12:53.479819+00:00
-- url     : https://prove2.me/theorems/91a7d399-4b59-5c32-9cdd-9b87ce1cc1ab
-- title:
--   Weil Lin A: one mem UAt
-- statement:
--   The Weil Lin A construction uses the one mem UAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalCharactersLinearBar.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalCharactersLinearBar.lean#L35-L38

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalGoodPlaceStatement
import Definitions.hex_75.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalGoodPlaceEquivariantStatement
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalUnramifiedVectorStatement
import Definitions.hex_32.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalSphericalValueStatement
import Definitions.hex_8a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniquenessStatement
import Definitions.hex_37.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterSmoothUnitaryStatement
import Definitions.hex_f2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalTranslationEquivariantStatement
import Definitions.hex_74.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalDeterminedByUnramifiedStatement
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearStatement
import Definitions.hex_06.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRightStatement
import Definitions.hex_44.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersLinearBar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_LocalUnitSubgroupClosure_one_mem_UAt
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilLinA

theorem GlobalTheory.WeilLinA.one_mem_UAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (Y : Spc F E n) {R : Type} [Zero R] (ev : AF F → R) : (1 : UA σ Y.J) ∈ UAt σ Y ev := by sorry
