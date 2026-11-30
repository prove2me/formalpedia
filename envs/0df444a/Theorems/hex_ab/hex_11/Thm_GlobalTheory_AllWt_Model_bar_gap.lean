-- Prove2me | Theorems.hex_ab.hex_11.Thm_GlobalTheory_AllWt_Model_bar_gap
-- name    : GlobalTheory.AllWt.Model.bar_gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:38.002876+00:00
-- url     : https://prove2.me/theorems/ab11b57b-a68e-55df-88fa-c254195b00ec
-- title:
--   Model: bar gap
-- statement:
--   The Model construction uses the bar gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L58-L63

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

theorem GlobalTheory.AllWt.Model.bar_gap (a : (E →+* ℂ) × ℕ → ℤ) (m : ℤ) (τ : Psi H) (hp : 0 < Dw.p) (hq : 0 < Dw.q) :
    weightOf Dw a m τ ⟨Dw.p - 1, by omega⟩ - weightOf Dw a m τ ⟨Dw.p, by omega⟩ =
      a (τ.1, Dw.p - 1) + a (conjEmb τ.1, Dw.q - 1) + 2 * m := by sorry
