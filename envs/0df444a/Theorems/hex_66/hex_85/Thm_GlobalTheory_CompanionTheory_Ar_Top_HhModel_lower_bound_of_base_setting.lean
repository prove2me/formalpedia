-- Prove2me | Theorems.hex_66.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_lower_bound_of_base_setting
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.lower_bound_of_base_setting
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:45.784139+00:00
-- url     : https://prove2.me/theorems/6685bd86-8ae7-537b-bd48-45a953a0055e
-- title:
--   Hh Model: lower bound of base setting
-- statement:
--   The Hh Model construction uses the lower bound of base setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L111-L123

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

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.lower_bound_of_base_setting (hL : LowerBoundComponent.Statement) (II : IntersectionSystem) (hII : IsIntersectionSystem II)
    (T : RootTower Ψ N) (Ch Cu rd Lval : ℝ) (B : ℕ) (c : T.Comp) (h3 : 3 * (N - T.j) + 1 ≤ N)
    (hB : 4 * Fintype.card Ψ + 2 ≤ B) (hB' : 4 * Fintype.card Ψ * N ^ 2 ≤ B)
    (hv : 0 ≤ T.vol c * testDeg Ψ N T.j) (h : T.HasBaseDegreeSetting II Ch Cu rd Lval B c) :
    -((Ch + Cu / 2) * Fintype.card Ψ * (N - T.j : ℕ) * bigLam B rd Lval) *
      (((dimX Ψ N T.j : ℝ) + 1) * (T.vol c * testDeg Ψ N T.j)) ≤ T.PPc II B c (testPoly T.j) := by sorry
