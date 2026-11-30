-- Prove2me | Theorems.hex_ab.hex_b1.Thm_Formalism_MainNotions_G_TopChoiceBounds_prime_power_band_sum_at_scale
-- name    : Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_sum_at_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:54:02.841691+00:00
-- url     : https://prove2.me/theorems/abb1c719-2400-587f-994c-04fee585d76f
-- title:
--   Top Choice Bounds: prime power band sum at scale
-- statement:
--   The Top Choice Bounds construction uses the prime power band sum at scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2015-L2080
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2015-L2080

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

theorem Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_sum_at_scale {D : D7} (L : SizeData₂ D) (r : ℝ) (hρ : r ≤ L.sc.x ^ (-2 : ℝ)) (hK : SizeK L)
    (h2 : 2 ≤ L.sc.x) (h12 : 12 ≤ L.sc.x ^ (1 - 2 * L.sc.eps / 3)) (Pd : ℕ → Prop) {hd : DecidablePred Pd}
    (hP : ∀ p : ℕ, Pd p → p.Prime ∧ L.sc.p0 D.R.k ≤ (p : ℝ) ∧ (p : ℝ) < L.sc.X' ∧
      ∃ d : ℕ, 1 ≤ d ∧ L.sc.X' * (1 - r) ≤ (p : ℝ) ^ d ∧ (p : ℝ) ^ d ≤ L.sc.X' * (1 + r)) :
    ∑ p ∈ (Finset.range ⌈L.sc.X'⌉₊).filter Pd, Real.log p / p ≤ L.sc.x ^ (-1 : ℝ) := by sorry
