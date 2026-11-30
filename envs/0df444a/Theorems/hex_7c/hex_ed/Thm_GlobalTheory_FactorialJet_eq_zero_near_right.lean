-- Prove2me | Theorems.hex_7c.hex_ed.Thm_GlobalTheory_FactorialJet_eq_zero_near_right
-- name    : GlobalTheory.FactorialJet.eq_zero_near_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:19.32827+00:00
-- url     : https://prove2.me/theorems/7ced9bdd-1ddd-59ae-be4c-8d88e1e038c9
-- title:
--   Factorial Jet: eq zero near right
-- statement:
--   The Factorial Jet construction uses the eq zero near right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFactorialBound.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFactorialBound.lean#L44-L62

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.FactorialJet
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.FactorialJet.eq_zero_near_right (g : ℕ → ℝ → E) (C ρ t0 : ℝ) (hρ : 0 < ρ)
    (hd : ∀ k t, HasDerivAt (g k) (g (k + 1) t) t)
    (hb : ∀ k t, ‖g k t‖ ≤ C * ρ ^ k * (k.factorial : ℝ)) (h0 : ∀ k, g k t0 = 0)
    (k : ℕ) (t : ℝ) (ht : t0 ≤ t) (ht' : ρ * (t - t0) < 1) : g k t = 0 := by sorry
