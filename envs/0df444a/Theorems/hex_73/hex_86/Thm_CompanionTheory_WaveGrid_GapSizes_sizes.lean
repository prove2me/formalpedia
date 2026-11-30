-- Prove2me | Theorems.hex_73.hex_86.Thm_CompanionTheory_WaveGrid_GapSizes_sizes
-- name    : CompanionTheory.WaveGrid.GapSizes.sizes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T06:27:40.217957+00:00
-- url     : https://prove2.me/theorems/738636b3-6bf1-5203-b39f-63450e6509d6
-- title:
--   Gap Sizes: sizes
-- statement:
--   The Gap Sizes construction uses the sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GapSizes.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GapSizes.lean#L7-L25

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_65.hex_8a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GapSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.GapSizes

theorem CompanionTheory.WaveGrid.GapSizes.sizes (Cg m N P s : ℝ) (hCg : 1000 ≤ Cg) (hm2 : 2 ≤ m) (hmN : m ≤ N) (hPN : N ^ 3 ≤ P) (hs : 1 ≤ s) :
    120 * N ^ 3 ≤ Cg * (m ^ 4 * s) * P / 4 ∧ 125 * m ^ 2 * N ^ 3 ≤ Cg * m ^ 4 * P / 32 := by sorry
