-- Prove2me | Theorems.hex_84.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_not_hhTestBound_two
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.not_hhTestBound_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:39.313499+00:00
-- url     : https://prove2.me/theorems/84d780e5-4f92-5eb4-9b7c-382080d3c51a
-- title:
--   Hh Model: not hh Test Bound two
-- statement:
--   The Hh Model construction uses the not hh Test Bound two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L71-L74

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.not_hhTestBound_two : ¬ HhTestBound (Ψ := Unit) (N := 2) 1 (fun _ => 2) := by sorry
