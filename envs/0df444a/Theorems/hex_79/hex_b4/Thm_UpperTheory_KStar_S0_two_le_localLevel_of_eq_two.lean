-- Prove2me | Theorems.hex_79.hex_b4.Thm_UpperTheory_KStar_S0_two_le_localLevel_of_eq_two
-- name    : UpperTheory.KStar.S0.two_le_localLevel_of_eq_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:17:23.847914+00:00
-- url     : https://prove2.me/theorems/79b4c07a-a47f-4fad-9705-0765e441c13b
-- title:
--   S0: two le local Level of eq two
-- statement:
--   The S0 construction uses the two le local Level of eq two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FactorizationConductorLeLocalLevel.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FactorizationConductorLeLocalLevel.lean#L24-L24

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.KStar UpperTheory.KStar.S0
open Formalism.BasicNotions
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)

theorem UpperTheory.KStar.S0.two_le_localLevel_of_eq_two (h : N.l i = 2) : 2 ≤ N.s0 i := by sorry
