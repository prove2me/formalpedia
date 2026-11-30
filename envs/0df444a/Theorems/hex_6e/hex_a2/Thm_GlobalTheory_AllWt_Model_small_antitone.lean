-- Prove2me | Theorems.hex_6e.hex_a2.Thm_GlobalTheory_AllWt_Model_small_antitone
-- name    : GlobalTheory.AllWt.Model.small_antitone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:43.550747+00:00
-- url     : https://prove2.me/theorems/6ea208bb-73ae-5e48-81b5-063c99429c7b
-- title:
--   Model: small antitone
-- statement:
--   The Model construction uses the small antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L65-L71

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt GlobalTheory.AllWt.Model
open NumberField IsDedekindDomain MeasureTheory Module
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}

theorem GlobalTheory.AllWt.Model.small_antitone (la : Weight Dw) (m : ℤ) (τ : Psi H)
    (h : ∀ i j : Fin (Dw.p + Dw.q), Dw.p ≤ i → i ≤ j → la τ j ≤ la τ i) (i j : ℕ) (hij : i ≤ j) (hj : j < Dw.q) :
    (wtOf Dw la m).1 (conjEmb τ.1, j) ≤ (wtOf Dw la m).1 (conjEmb τ.1, i) := by sorry
