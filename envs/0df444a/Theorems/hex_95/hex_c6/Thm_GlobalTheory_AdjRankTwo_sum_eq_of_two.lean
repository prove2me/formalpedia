-- Prove2me | Theorems.hex_95.hex_c6.Thm_GlobalTheory_AdjRankTwo_sum_eq_of_two
-- name    : GlobalTheory.AdjRankTwo.sum_eq_of_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:21:10.971137+00:00
-- url     : https://prove2.me/theorems/95c6e431-480a-59cb-a6a5-08df50f930d2
-- title:
--   Adj Rank Two: sum eq of two
-- statement:
--   The Adj Rank Two construction uses the sum eq of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFlagPairIndependent.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFlagPairIndependent.lean#L24-L33

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairSameStepsPointEqStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairTwoStepExchangeStatement
import Definitions.hex_f9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairIndependent
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open GlobalTheory GlobalTheory.AdjRankTwo

theorem GlobalTheory.AdjRankTwo.sum_eq_of_two {r : ℕ} (f g : Fin r → ℚ) (a b : Fin r) (hab : a ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → f i = g i) (h2 : f a + f b = g a + g b) : ∑ i, f i = ∑ i, g i := by sorry
