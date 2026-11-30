-- Prove2me | Theorems.hex_8a.hex_d4.Thm_GlobalTheory_DI_AltClosed_alt_closed
-- name    : GlobalTheory.DI.AltClosed.alt_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T12:34:31.453448+00:00
-- url     : https://prove2.me/theorems/8ad4d1d0-4227-4892-a855-88f004706067
-- title:
--   Alt Closed: alt closed
-- statement:
--   The Alt Closed construction uses the alt closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/AlternatingProductCocycle.lean#L283-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/AlternatingProductCocycle.lean#L283-L296

import Mathlib
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Definitions.hex_3e.hex_74.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_AlternatingProductCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.DI
open GlobalTheory GlobalTheory.DI GlobalTheory.DI.AltClosed
variable {K : Type} [CommRing K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type} [LinearOrder ι]

theorem GlobalTheory.DI.AltClosed.alt_closed (p : ℕ) (d : ExteriorAlgebra K V →+ ExteriorAlgebra K V) (f : ι → V →+ V)
    (h : ι → ι → V →+ K) (hd : IsOddDer d) (hD : IsDatum p d f h) (a : ℕ) (v : Fin a → V) :
    Dtot d (alt f h a v) = 0 ∧ alt f h a v ∅ = 0 := by sorry
