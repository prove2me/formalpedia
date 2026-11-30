-- Prove2me | Theorems.hex_84.hex_96.Thm_UpperTheory_isAdicComplete_adjoinRoot_of_monic
-- name    : UpperTheory.isAdicComplete_adjoinRoot_of_monic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:36.922731+00:00
-- url     : https://prove2.me/theorems/8496a8af-f70e-4c34-bbf4-2d1aeb684bd6
-- title:
--   Upper Theory: is Adic Complete adjoin Root of monic
-- statement:
--   The Upper Theory construction uses the is Adic Complete adjoin Root of monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusTwistedNorms/IsAdicCompleteAdjoinRootOfMonic.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusTwistedNorms/IsAdicCompleteAdjoinRootOfMonic.lean#L6-L36

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicArithmetic_FrobeniusTwistedNorms_IsAdicCompleteAdjoinRootOfMonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.isAdicComplete_adjoinRoot_of_monic :
    ∀ (O : Type) [CommRing O] (m : Ideal O) [IsAdicComplete m O] (f : O[X]), f.Monic → IsAdicComplete (m.map (AdjoinRoot.of f)) (AdjoinRoot f) := by sorry
