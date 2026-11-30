-- Prove2me | Theorems.hex_d0.hex_86.Thm_UpperTheory_V_Pa_Til_algebraMap_eq
-- name    : UpperTheory.V.Pa.Til.algebraMap_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:42.07515+00:00
-- url     : https://prove2.me/theorems/d0866a1c-82c3-5585-8cc2-3108b2f84e9d
-- title:
--   Til: algebra Map eq
-- statement:
--   The Til construction uses the algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L27-L27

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

theorem UpperTheory.V.Pa.Til.algebraMap_eq : algebraMap R (Til O O' R) = ι O O' R := by sorry
