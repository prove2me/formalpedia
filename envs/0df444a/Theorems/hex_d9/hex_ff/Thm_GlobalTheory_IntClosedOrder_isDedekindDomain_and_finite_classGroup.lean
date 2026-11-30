-- Prove2me | Theorems.hex_d9.hex_ff.Thm_GlobalTheory_IntClosedOrder_isDedekindDomain_and_finite_classGroup
-- name    : GlobalTheory.IntClosedOrder.isDedekindDomain_and_finite_classGroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:20.355022+00:00
-- url     : https://prove2.me/theorems/d9ff5e28-6b8b-441f-b1d3-3956a40ef4e5
-- title:
--   Int Closed Order: is Dedekind Domain and finite class Group
-- statement:
--   The Int Closed Order construction uses the is Dedekind Domain and finite class Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L23-L35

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

theorem GlobalTheory.IntClosedOrder.isDedekindDomain_and_finite_classGroup : ∀ (A : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] [Module.Finite ℤ A],
    IsDedekindDomain A ∧ Finite (ClassGroup A) := by sorry
