-- Prove2me | Theorems.hex_93.hex_83.Thm_GlobalTheory_AllWt_Model_canonical_exponents
-- name    : GlobalTheory.AllWt.Model.canonical_exponents
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:15:48.339629+00:00
-- url     : https://prove2.me/theorems/9383b9b1-7e56-5f12-997e-6de0b53035ac
-- title:
--   Model: canonical exponents
-- statement:
--   The Model construction uses the canonical exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CanonicalExponents.lean#L73-L76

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

theorem GlobalTheory.AllWt.Model.canonical_exponents (τ : Psi H) (i j : ℕ) (hi : i < Dw.p) (hj : j < Dw.q) :
    (wtOf Dw (fun _ k => if (k : ℕ) < Dw.p then (Dw.q : ℤ) else -(Dw.p : ℤ)) 0).1 (τ.1, i) = Dw.q ∧
      (wtOf Dw (fun _ k => if (k : ℕ) < Dw.p then (Dw.q : ℤ) else -(Dw.p : ℤ)) 0).1 (conjEmb τ.1, j) = Dw.p := by sorry
