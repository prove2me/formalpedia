-- Prove2me | Theorems.hex_81.hex_1e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_map_mem_arcSpan
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.map_mem_arcSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:31:09.120106+00:00
-- url     : https://prove2.me/theorems/811edd38-8612-4af0-98de-86bb18e64aef
-- title:
--   Iterated Phi Homomorphisms: map mem arc Span
-- statement:
--   The Iterated Phi Homomorphisms construction uses the map mem arc Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L128-L141

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.map_mem_arcSpan {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L') (c : ZMod n) (ell : ℕ)
    (Λ : PowerSeries O) : ∀ v ∈ L.W c ell Λ, h.f v ∈ L'.W c ell Λ := by sorry
