-- Prove2me | Theorems.hex_cc.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhTestBound_line
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhTestBound_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:35:07.160019+00:00
-- url     : https://prove2.me/theorems/cc2d7a65-4e73-519c-94f1-d24a48e7131c
-- title:
--   Hh Model: hh Test Bound line
-- statement:
--   The Hh Model construction uses the hh Test Bound line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L61-L64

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

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhTestBound_line (hh : RP Unit 2 → ℝ) : HhTestBound 1 hh ↔ hh (X ((), 1) ^ 2) ≤ Real.log 3 := by sorry
