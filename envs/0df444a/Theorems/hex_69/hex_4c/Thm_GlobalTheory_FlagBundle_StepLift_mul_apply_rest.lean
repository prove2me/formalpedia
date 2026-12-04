-- Prove2me | Theorems.hex_69.hex_4c.Thm_GlobalTheory_FlagBundle_StepLift_mul_apply_rest
-- name    : GlobalTheory.FlagBundle.StepLift.mul_apply_rest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:25:02.366888+00:00
-- url     : https://prove2.me/theorems/694cf2d3-51da-5297-a1b9-d8d059268bd9
-- title:
--   Step Lift: mul apply rest
-- statement:
--   The Step Lift construction uses the mul apply rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueProjectiveBundleFlagRefinement.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueProjectiveBundleFlagRefinement.lean#L14-L23

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueProjectiveBundleFlagRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.StepLift
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
variable {ι : Type} {m k k' : ι → ℕ} {τ : ι} {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.StepLift.mul_apply_rest {O : Subring K} (g : Mat m K) {h : Mat m K} (hh : Par k O h) (a : Fin (m τ))
    (j : Rest m k τ) : (g * h) τ a j.1 = ∑ l : Rest m k τ, g τ a l.1 * h τ l.1 j.1 := by sorry
