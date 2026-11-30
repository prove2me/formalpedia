-- Prove2me | Theorems.hex_6f.hex_0e.Thm_Formalism_ExponentWindows_E_S1_hom_pull
-- name    : Formalism.ExponentWindows.E.S1.hom_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:31:50.762616+00:00
-- url     : https://prove2.me/theorems/6f0e6d38-26ab-4e0e-b649-7c34e7b76234
-- title:
--   S1: hom pull
-- statement:
--   The S1 construction uses the hom pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L210-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L210-L216

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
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
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')

theorem Formalism.ExponentWindows.E.S1.hom_pull (c : ZMod n) (k : ℕ) {v : V} (hv : v ∈ L.pull c k) : h.f v ∈ L'.pull c k := by sorry
