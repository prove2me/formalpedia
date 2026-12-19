-- Prove2me | Theorems.hex_83.hex_84.Thm_UpperTheory_V_Af_Rn_lowTwo
-- name    : UpperTheory.V.Af.Rn.lowTwo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:30:18.747221+00:00
-- url     : https://prove2.me/theorems/838423fb-3fa5-526b-9a3d-406af326749a
-- title:
--   Rn: low Two
-- statement:
--   The Rn construction uses the low Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/LowTwo.lean#L4-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/LowTwo.lean#L4-L77

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_cc.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_LowTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Complex

theorem UpperTheory.V.Af.Rn.lowTwo :
    UpperTheory.V.Af.Rn.Sl2Two → UpperTheory.V.Af.Rn.LowTwo := by sorry
