-- Prove2me | Theorems.hex_50.hex_19.Thm_UpperTheory_isKFinite_totallyRealModel_of_isKFinite
-- name    : UpperTheory.isKFinite_totallyRealModel_of_isKFinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:29.71715+00:00
-- url     : https://prove2.me/theorems/50196c6b-c128-5c13-8a91-5e3c4a26ac52
-- title:
--   Upper Theory: is KFinite totally Real Model of is KFinite
-- statement:
--   The Upper Theory construction uses the is KFinite totally Real Model of is KFinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsKFiniteTotallyRealModelOfIsKFinite.lean#L5-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsKFiniteTotallyRealModelOfIsKFinite.lean#L5-L49

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.isKFinite_totallyRealModel_of_isKFinite :
    UpperTheory.V.Fb.KFinTo := by sorry
