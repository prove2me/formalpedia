-- Prove2me | Theorems.hex_bf.hex_6e.Thm_UpperTheory_V_Pa_pFromAut_of
-- name    : UpperTheory.V.Pa.pFromAut_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:42:38.386765+00:00
-- url     : https://prove2.me/theorems/bf6edf1e-9e47-5e7f-a29c-2dab9054ab1c
-- title:
--   Pa: p From Aut of
-- statement:
--   The Pa construction uses the p From Aut of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/PFromAutOf.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/PFromAutOf.lean#L116-L131

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_02.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_UnipPow
import Definitions.hex_f7.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_IpEq
import Definitions.hex_c7.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_StableIff
import Definitions.hex_f0.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_TypeIDisc
import Definitions.hex_8f.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ThickNonSS
import Definitions.hex_84.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_CoefficientExtensionPreservesConditionsAndDet
import Definitions.hex_45.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConstMap
import Definitions.hex_0e.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsAdjoinCoeffCharacterSubMemMaximalIdealPow
import Definitions.hex_91.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PFromAutOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open UpperTheory UpperTheory.V UpperTheory.V.Pa

theorem UpperTheory.V.Pa.pFromAut_of (hN : Norm) (hC : Choice) (hP : ArPl) (h1 : FirstOrderDualArithmeticBound) (h2 : TaylorWilesObstructionBound) (hR : Raw) : PfromAut := by sorry
