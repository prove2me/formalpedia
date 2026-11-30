-- Prove2me | Theorems.hex_98.hex_96.Thm_GlobalTheory_T_integrally_closed_finite_dedekind_class_finite
-- name    : GlobalTheory.T.integrally_closed_finite_dedekind_class_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:27:24.192461+00:00
-- url     : https://prove2.me/theorems/98963dfb-96ee-4dc5-a4c8-06f6ef5f5a06
-- title:
--   T: integrally closed finite dedekind class finite
-- statement:
--   The T construction uses the integrally closed finite dedekind class finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFiniteStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFiniteStatement.lean#L6-L8

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite
import Mathlib
import Definitions.hex_31.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrally_closed_finite_dedekind_class_finite : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [Module.Finite ℤ A],
    IsDedekindDomain A ∧ Finite (ClassGroup A) := by sorry
