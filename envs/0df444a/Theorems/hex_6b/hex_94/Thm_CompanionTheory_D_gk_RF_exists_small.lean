-- Prove2me | Theorems.hex_6b.hex_94.Thm_CompanionTheory_D_gk_RF_exists_small
-- name    : CompanionTheory.D.gk.RF.exists_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:21:57.562075+00:00
-- url     : https://prove2.me/theorems/6b94eb2b-e9d4-4d78-8752-423d7cf71a1b
-- title:
--   RF: exists small
-- statement:
--   The RF construction uses the exists small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/FiniteDimensionalFromLinearForms.lean#L216-L220

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF

theorem CompanionTheory.D.gk.RF.exists_small {M : ℝ≥0∞} (hM : M ≠ ∞) : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d * M ≤ 8⁻¹ := by sorry
