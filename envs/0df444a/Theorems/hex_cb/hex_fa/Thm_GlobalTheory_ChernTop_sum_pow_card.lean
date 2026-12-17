-- Prove2me | Theorems.hex_cb.hex_fa.Thm_GlobalTheory_ChernTop_sum_pow_card
-- name    : GlobalTheory.ChernTop.sum_pow_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:45:38.531675+00:00
-- url     : https://prove2.me/theorems/cbfaa8b4-8840-5d78-9217-7a6140b06988
-- title:
--   Chern Top: sum pow card
-- statement:
--   The Chern Top construction uses the sum pow card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartCombinationPower.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernPartCombinationPower.lean#L28-L37

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_16.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralIndependentOfCoefficient
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_fb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartCombinationPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open GlobalTheory.Points GlobalTheory.HermFrame
open scoped Classical
open GlobalTheory GlobalTheory.ChernTop

theorem GlobalTheory.ChernTop.sum_pow_card {R α : Type} [CommRing R] (t : α → R) (ht : ∀ a, t a * t a = 0) (s : Finset α) :
    (∑ a ∈ s, t a) ^ s.card = (s.card.factorial : R) * ∏ a ∈ s, t a ∧ (∑ a ∈ s, t a) ^ (s.card + 1) = 0 := by sorry
