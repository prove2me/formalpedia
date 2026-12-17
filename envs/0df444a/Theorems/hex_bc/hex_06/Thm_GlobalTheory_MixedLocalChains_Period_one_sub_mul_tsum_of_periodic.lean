-- Prove2me | Theorems.hex_bc.hex_06.Thm_GlobalTheory_MixedLocalChains_Period_one_sub_mul_tsum_of_periodic
-- name    : GlobalTheory.MixedLocalChains.Period.one_sub_mul_tsum_of_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:43:35.714493+00:00
-- url     : https://prove2.me/theorems/bc06aae6-d604-5afc-b137-72fd111ad69d
-- title:
--   Period: one sub mul tsum of periodic
-- statement:
--   The Period construction uses the one sub mul tsum of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L15-L28

import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.Period
open Finset

theorem GlobalTheory.MixedLocalChains.Period.one_sub_mul_tsum_of_periodic (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (o : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, a (n + o) = a n) (B : ℝ) (hB : ∀ n, |a n| ≤ B) :
    (1 - r ^ o) * ∑' n : ℕ, r ^ (n + 1) * a n = ∑ n ∈ range o, r ^ (n + 1) * a n := by sorry
