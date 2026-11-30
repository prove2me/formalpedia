-- Prove2me | Theorems.hex_cc.hex_69.Thm_UpperTheory_V_Pa_Til_map_s
-- name    : UpperTheory.V.Pa.Til.map_s
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:36.350192+00:00
-- url     : https://prove2.me/theorems/cc69d1d6-3e25-478b-bd55-c311d0410fe2
-- title:
--   Til: map s
-- statement:
--   The Til construction uses the map s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean#L49-L49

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
variable {O R} {R' : Type} [CommRing R'] [Algebra O R']

theorem UpperTheory.V.Pa.Til.map_s (f : R →ₐ[O] R') : map O' f (s O O' R) = s O O' R' := by sorry
