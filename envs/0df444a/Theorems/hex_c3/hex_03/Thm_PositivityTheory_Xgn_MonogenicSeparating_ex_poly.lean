-- Prove2me | Theorems.hex_c3.hex_03.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_poly
-- name    : PositivityTheory.Xgn.MonogenicSeparating.ex_poly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:24.297895+00:00
-- url     : https://prove2.me/theorems/c3030754-2480-4296-8b27-7c0c4229c4c0
-- title:
--   Monogenic Separating: ex poly
-- statement:
--   The Monogenic Separating construction uses the ex poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L278-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L278-L347

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.ex_poly (E : Type) [Field E] [NumberField E] (V : Type) [CommRing V] [IsLocalRing V]
    (S : Type) [Fintype S] (e : S → (𝓞 E →+* V)) (c : 𝓞 E →+* V)
    (hS : ∀ s a, ¬ IsUnit (e s a - c a)) :
    ∃ π : 𝓞 E, ∀ a : 𝓞 E, ∃ g : V[X], ∀ s, e s a = g.eval (e s π) := by sorry
