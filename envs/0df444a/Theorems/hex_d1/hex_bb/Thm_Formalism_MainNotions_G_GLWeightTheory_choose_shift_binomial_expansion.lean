-- Prove2me | Theorems.hex_d1.hex_bb.Thm_Formalism_MainNotions_G_GLWeightTheory_choose_shift_binomial_expansion
-- name    : Formalism.MainNotions.G.GLWeightTheory.choose_shift_binomial_expansion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:30:57.674172+00:00
-- url     : https://prove2.me/theorems/d1bb1cf1-d5f9-56a1-b834-52f8278142d6
-- title:
--   GLWeight Theory: choose shift binomial expansion
-- statement:
--   The GLWeight Theory construction uses the choose shift binomial expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L83-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L83-L108

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.choose_shift_binomial_expansion (P rho M e : ℕ) :
    (((rho + P * e).choose M : ℕ) : ℤ) = ∑ l ∈ range (M + 1), binomialExpansionCoeff P rho M l * ((e.choose l : ℕ) : ℤ) := by sorry
