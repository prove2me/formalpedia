-- Prove2me | Theorems.hex_8e.hex_0d.Thm_Formalism_MainNotions_G_TopChoiceBounds_prime_power_band_log_sum_le
-- name    : Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_log_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:54:05.751248+00:00
-- url     : https://prove2.me/theorems/8e0dcd18-78a6-5346-8101-98bca91f361d
-- title:
--   Top Choice Bounds: prime power band log sum le
-- statement:
--   The Top Choice Bounds construction uses the prime power band log sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1907-L1955
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1907-L1955

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions

theorem Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_log_sum_le (X ρ P₀ : ℝ) (d : ℕ) (hd : 1 ≤ d) (hX : 1 ≤ X) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) (hP : 1 ≤ P₀)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, P₀ ≤ (p : ℝ) ∧ (p : ℝ) < X ∧ X * (1 - ρ) ≤ (p : ℝ) ^ d ∧ (p : ℝ) ^ d ≤ X * (1 + ρ)) :
    ∑ p ∈ S, Real.log p / p ≤ Real.log X * (3 * ρ + 1 / P₀) := by sorry
