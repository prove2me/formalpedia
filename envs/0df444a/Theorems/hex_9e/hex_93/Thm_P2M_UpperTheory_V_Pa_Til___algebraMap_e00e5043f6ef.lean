-- Prove2me | Theorems.hex_9e.hex_93.Thm_P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef
-- name    : P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:19:45.459435+00:00
-- url     : https://prove2.me/theorems/9e93e6b3-eb38-4dca-940f-415bfe064b6a
-- title:
--   P2 M Upper Theory V Pa Til   algebra Map e00e5043f6ef: P2 M Upper Theory V Pa Til   algebra Map e00e5043f6ef
-- statement:
--   The P2 M Upper Theory V Pa Til   algebra Map e00e5043f6ef construction uses the P2 M Upper Theory V Pa Til   algebra Map e00e5043f6ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L33-L37

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa
open UpperTheory.V.Pa.Til
variable (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]

theorem P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef (a : O) : ι O O' R (algebraMap O R a) = algebraMap O' (Til O O' R) (algebraMap O O' a) := by sorry

alias «UpperTheory».«V».«Pa».«Til».«ι_algebraMap» := P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef
