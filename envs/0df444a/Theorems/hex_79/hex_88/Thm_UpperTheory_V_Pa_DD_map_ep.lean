-- Prove2me | Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
-- name    : UpperTheory.V.Pa.DD.map_ep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:15:23.923591+00:00
-- url     : https://prove2.me/theorems/7988bd3f-8422-405b-ae19-aa1e76c5068a
-- title:
--   DD: map ep
-- statement:
--   The DD construction uses the map ep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/MapEta.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/MapEta.lean#L28-L28

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {A X X' : Type} [CommRing A] [CommRing X] [CommRing X'] [Algebra A X] [Algebra A X'] (g : ℕ) (f : X →ₐ[A] X')
  (x : DD X g)

theorem UpperTheory.V.Pa.DD.map_ep (j) : (DD.map g f x).ep j = f (x.ep j) := by sorry

attribute [defeq] UpperTheory.V.Pa.DD.map_ep
