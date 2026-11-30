-- Prove2me | Theorems.hex_5e.hex_38.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_of_span
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.sm_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:33:02.425739+00:00
-- url     : https://prove2.me/theorems/5e380adf-5f4b-423b-8761-44660ec33e86
-- title:
--   Idempotent Normal Forms Rho Facts: sm of span
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the sm of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L34-L37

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
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.sm_of_span {a b : PowerSeries O} (h : b ∈ Ideal.span {a})
    {S : Submodule (PowerSeries O) V} {u : V} (hu : u ∈ S) : b • u ∈ sm a S := by sorry
