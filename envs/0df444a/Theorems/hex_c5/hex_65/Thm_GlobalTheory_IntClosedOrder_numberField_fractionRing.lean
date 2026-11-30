-- Prove2me | Theorems.hex_c5.hex_65.Thm_GlobalTheory_IntClosedOrder_numberField_fractionRing
-- name    : GlobalTheory.IntClosedOrder.numberField_fractionRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:32.833855+00:00
-- url     : https://prove2.me/theorems/c5659773-60ac-4cdd-8e7b-2e87c5c7bca4
-- title:
--   Int Closed Order: number Field fraction Ring
-- statement:
--   The Int Closed Order construction uses the number Field fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L5-L12

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntClosedOrder

theorem GlobalTheory.IntClosedOrder.numberField_fractionRing (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Module.Finite ℤ A] : NumberField (FractionRing A) := by sorry
