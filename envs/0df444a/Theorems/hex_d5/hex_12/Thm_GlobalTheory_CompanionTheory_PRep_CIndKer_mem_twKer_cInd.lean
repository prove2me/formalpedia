-- Prove2me | Theorems.hex_d5.hex_12.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_mem_twKer_cInd
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.mem_twKer_cInd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:24.48423+00:00
-- url     : https://prove2.me/theorems/d512a011-8913-5491-af2a-e4a9dfd3ce53
-- title:
--   CInd Ker: mem tw Ker c Ind
-- statement:
--   The CInd Ker construction uses the mem tw Ker c Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L231-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L231-L308

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.mem_twKer_cInd : ∀ {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (H U : Subgroup G) [U.Normal], U ≤ H →
    (∀ O : Set G, O ∈ nhds (1 : G) → ∃ K : Subgroup G, IsOpen (K : Set G) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ O) →
    ∀ (σ : Representation ℂ H W), IsSmooth σ → ∀ f : cIndSpace H σ,
      (∀ g, f.1.1.1 g ∈ twKer σ (U.subgroupOf H) 1) → f ∈ twKer (cInd H σ) U 1 := by sorry
