-- Prove2me | Theorems.hex_da.hex_10.Thm_Mata2024_Bridges_terminalRewardFromIntegrableVersion
-- name    : Mata2024.Bridges.terminalRewardFromIntegrableVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:35:41.418452+00:00
-- url     : https://prove2.me/theorems/da10ea39-30b3-58b6-aa2f-fb91810e1017
-- title:
--   Terminal Reward From Integrable Version
-- statement:
--   Terminal Reward From Integrable Version. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.terminalRewardFromIntegrableVersion {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a x : ℝ) (π : Policy Ω) (w : ℝ→ℝ) (G : Ω×ℝ→ℝ) (hmG : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      G (ω,t) = Real.exp (-a*t)*w (reserve M x π t.toNNReal ω))
    (hI : Integrable G (P.prod (volume.restrict (Ici (0:ℝ))))) :
    terminalReward M a x π w = (fullOccupation M a x π w : EReal) := by sorry
