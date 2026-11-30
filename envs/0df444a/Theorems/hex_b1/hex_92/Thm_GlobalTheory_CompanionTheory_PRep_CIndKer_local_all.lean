-- Prove2me | Theorems.hex_b1.hex_92.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_local_all
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.local_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:20.814162+00:00
-- url     : https://prove2.me/theorems/b192cd37-c156-5270-86b3-960c43bd5d31
-- title:
--   CInd Ker: local all
-- statement:
--   The CInd Ker construction uses the local all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L194-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L194-L229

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

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.local_all (H U : Subgroup G) [U.Normal] (hUH : U ≤ H) (σ : Representation ℂ H W)
    (hσ : IsSmooth σ) (c : G) (x : W) (hx : x ∈ twKer σ (U.subgroupOf H) 1) :
    ∃ O ∈ 𝓝 (1 : G), ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      (K : Set G) ⊆ O → ∃ y ∈ twKer (cInd H σ) U 1,
        (∀ (b : H), ∀ k ∈ K, y.1.1.1 ((b : G) * c * k) = σ b x) ∧
        ∀ g, g ∉ dc H K c → y.1.1.1 g = 0 := by sorry
