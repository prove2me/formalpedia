-- Prove2me | Theorems.hex_a3.hex_53.Thm_CompanionTheory_D_gk_RF_Disc_countable
-- name    : CompanionTheory.D.gk.RF.Disc.countable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:31.903948+00:00
-- url     : https://prove2.me/theorems/a353c5b2-e553-5632-809e-30512e933c15
-- title:
--   Disc: countable
-- statement:
--   The Disc construction uses the countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L10-L16

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_6b.hex_a7.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ParabolicSubgroupDecomposition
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

theorem CompanionTheory.D.gk.RF.Disc.countable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {Λ : Subgroup G} (h : Disc Λ) : Countable Λ := by sorry
