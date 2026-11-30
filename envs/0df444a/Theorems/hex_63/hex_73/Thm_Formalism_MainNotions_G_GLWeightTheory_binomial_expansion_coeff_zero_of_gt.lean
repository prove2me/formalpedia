-- Prove2me | Theorems.hex_63.hex_73.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_expansion_coeff_zero_of_gt
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomial_expansion_coeff_zero_of_gt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:24.438668+00:00
-- url     : https://prove2.me/theorems/6373574e-09f8-520c-bf9d-9db629d419d0
-- title:
--   GLWeight Theory: binomial expansion coeff zero of gt
-- statement:
--   The GLWeight Theory construction uses the binomial expansion coeff zero of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L63-L69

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

theorem Formalism.MainNotions.G.GLWeightTheory.binomial_expansion_coeff_zero_of_gt (P rho M l : ℕ) (h : M < l) : binomialExpansionCoeff P rho M l = 0 := by sorry
