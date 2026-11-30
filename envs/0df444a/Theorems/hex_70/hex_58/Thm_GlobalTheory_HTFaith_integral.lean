-- Prove2me | Theorems.hex_70.hex_58.Thm_GlobalTheory_HTFaith_integral
-- name    : GlobalTheory.HTFaith.integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:57.017132+00:00
-- url     : https://prove2.me/theorems/7058a5ae-4462-5da8-b799-0b9118e8d315
-- title:
--   HTFaith: integral
-- statement:
--   The HTFaith construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L91-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderFaithfulLattice.lean#L91-L163

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith

theorem GlobalTheory.HTFaith.integral (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (c : 𝓞 D.F)
    (h : ∀ y : D.La, ∃ z : D.La, algebraMap (𝓞 D.F) D.O c • y = (p : ℤ) • z) :
    ∃ c' : 𝓞 D.F, c = (p : ℤ) • c' := by sorry
