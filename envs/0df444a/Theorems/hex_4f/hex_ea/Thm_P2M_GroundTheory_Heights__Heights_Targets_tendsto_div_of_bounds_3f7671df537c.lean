-- Prove2me | Theorems.hex_4f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:23.163689+00:00
-- url     : https://prove2.me/theorems/4feaea6f-1f92-5ace-8db5-4d4f4a454425
-- title:
--   P2 M Ground Theory Heights  Heights Targets tendsto div of bounds 3f7671df537c: P2 M Ground Theory Heights  Heights Targets tendsto div of bounds 3f7671df537c
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets tendsto div of bounds 3f7671df537c construction uses the P2 M Ground Theory Heights  Heights Targets tendsto div of bounds 3f7671df537c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHS.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHS.lean#L13-L25

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_5e.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c {h c : ℕ → ℝ} {T : ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (T - ε) * c n ≤ h n)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (T + ε) * c n) :
    Tendsto (fun n => h n / c n) atTop (𝓝 T) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«tendsto_div_of_bounds» := P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
