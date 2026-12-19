-- Prove2me | Theorems.hex_76.hex_0e.Thm_UpperTheory_V_Z_Win_A4_splitIrr
-- name    : UpperTheory.V.Z.Win.A4.splitIrr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:59:49.36544+00:00
-- url     : https://prove2.me/theorems/760e922a-1c2c-5a46-b00e-388b47bf0b15
-- title:
--   A4: split Irr
-- statement:
--   The A4 construction uses the split Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/SplitIrr.lean#L187-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/SplitIrr.lean#L187-L227

import Definitions.hex_2c.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_SplitIrr
import Definitions.hex_e4.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PAdicTorsionHoms_SplitCM
import Definitions.hex_f5.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsQuadraticSignCharacter
import Definitions.hex_ec.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_TwCard
import Definitions.hex_2c.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ResTwo
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDecompositionSubgroupIff
import Definitions.hex_39.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_SplitIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Br UpperTheory.V.Z.Win
open UpperTheory.V.Z.Win.A4.SplitIrreducibility

theorem UpperTheory.V.Z.Win.A4.splitIrr :
    SplitIrr := by sorry
