-- Prove2me | Theorems.hex_7c.hex_6b.Thm_GlobalTheory_LKRes_orbSum_of_twCent_eq_top
-- name    : GlobalTheory.LKRes.orbSum_of_twCent_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:03:35.354462+00:00
-- url     : https://prove2.me/theorems/7c6b3f81-0831-46f2-a42d-80fee9fbd2d4
-- title:
--   LKRes: orb Sum of tw Cent eq top
-- statement:
--   The LKRes construction uses the orb Sum of tw Cent eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwOrbMEqTwOrbUOfNormal.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwOrbMEqTwOrbUOfNormal.lean#L29-L44

import Mathlib
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes
variable {G : Type} [Group G]

theorem GlobalTheory.LKRes.orbSum_of_twCent_eq_top (θ : G →* G) (K : Subgroup G) (δ : G) (h : GlobalTheory.BCT.twCent θ δ = ⊤) :
    ∃ x : G, ∀ (w : G → ℝ) (f : G → ℂ), GlobalTheory.LKLoc.orbSum θ K δ w f = (w x : ℂ) * f δ := by sorry
