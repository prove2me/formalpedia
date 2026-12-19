-- Prove2me | Theorems.hex_8c.hex_2a.Thm_UpperTheory_V_Z_Win_Birth_good_of_isCuspFormR
-- name    : UpperTheory.V.Z.Win.Birth.good_of_isCuspFormR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:55:27.973108+00:00
-- url     : https://prove2.me/theorems/8c2a8b0f-adb7-5f55-8e4f-08da87e93244
-- title:
--   Birth: good of is Cusp Form R
-- statement:
--   The Birth construction uses the good of is Cusp Form R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/GenericR.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/GenericR.lean#L14-L46

import Definitions.hex_d0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_MixSeedPAlt
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_f7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageOfIsCuspForm
import Definitions.hex_d7.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousOfIsOpenStab
import Definitions.hex_3c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_GenericR
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic UpperTheory.V
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Birth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.V.Z.Win.Birth.good_of_isCuspFormR (a : ℕ) (ψ : AddChar (Ad F) ℂ) (φ : TR.Sm F a) (h : TR.IsCuspForm φ) :
    Good ψ (a - 1) φ.1 := by sorry
