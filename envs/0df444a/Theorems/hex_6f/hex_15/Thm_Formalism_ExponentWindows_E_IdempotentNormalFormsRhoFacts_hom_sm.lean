-- Prove2me | Theorems.hex_6f.hex_15.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_hom_sm
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.hom_sm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:28.029139+00:00
-- url     : https://prove2.me/theorems/6f15a9dc-523b-4b6c-b037-d719300a27ab
-- title:
--   Idempotent Normal Forms Rho Facts: hom sm
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the hom sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L357-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L357-L362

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.hom_sm {a : PowerSeries O} {S : Submodule (PowerSeries O) V}
    {S' : Submodule (PowerSeries O) V'} (hS : ∀ v ∈ S, h.f v ∈ S') {v : V} (hv : v ∈ sm a S) :
    h.f v ∈ sm a S' := by sorry
