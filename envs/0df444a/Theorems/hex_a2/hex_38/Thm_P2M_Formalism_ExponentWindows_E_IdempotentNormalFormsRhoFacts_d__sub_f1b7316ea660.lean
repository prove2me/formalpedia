-- Prove2me | Theorems.hex_a2.hex_38.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:33:06.675582+00:00
-- url     : https://prove2.me/theorems/a238a575-7760-4446-82d0-448f6ba4e8c7
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub f1b7316ea660: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub f1b7316ea660
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub f1b7316ea660 construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub f1b7316ea660 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L192-L195

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660 (a b : ZMod n → V) : L.dγ (a - b) = L.dγ a - L.dγ b := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«dγ_sub» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_f1b7316ea660
