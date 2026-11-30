-- Prove2me | Theorems.hex_cc.hex_71.Thm_CompanionTheory_D_gk_RF_Disc_exists_nhds
-- name    : CompanionTheory.D.gk.RF.Disc.exists_nhds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:31.503974+00:00
-- url     : https://prove2.me/theorems/cc718685-a9c6-5dc8-a354-599544fc1974
-- title:
--   Disc: exists nhds
-- statement:
--   The Disc construction uses the exists nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L18-L29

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

theorem CompanionTheory.D.gk.RF.Disc.exists_nhds {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] {Λ : Subgroup G} (h : Disc Λ) :
    ∃ O ∈ 𝓝 (1 : G), ∀ a ∈ O, ∀ b ∈ O, a * b⁻¹ ∈ Λ → a = b := by sorry
