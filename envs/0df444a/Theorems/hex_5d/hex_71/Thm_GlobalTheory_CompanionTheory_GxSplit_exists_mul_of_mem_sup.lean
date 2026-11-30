-- Prove2me | Theorems.hex_5d.hex_71.Thm_GlobalTheory_CompanionTheory_GxSplit_exists_mul_of_mem_sup
-- name    : GlobalTheory.CompanionTheory.GxSplit.exists_mul_of_mem_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:29.267433+00:00
-- url     : https://prove2.me/theorems/5d716e76-19b4-5060-b7df-e4dd2226cd71
-- title:
--   Gx Split: exists mul of mem sup
-- statement:
--   The Gx Split construction uses the exists mul of mem sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernel.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernel.lean#L11-L28

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_9a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GxSplit
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology

theorem GlobalTheory.CompanionTheory.GxSplit.exists_mul_of_mem_sup {G : Type*} [Group G] {A K : Subgroup G}
    (hc : ∀ w ∈ A, ∀ g ∈ K, w * g * w⁻¹ ∈ K) {g : G} (hg : g ∈ K ⊔ A) :
    ∃ u ∈ A, ∃ h ∈ K, g = u * h := by sorry
