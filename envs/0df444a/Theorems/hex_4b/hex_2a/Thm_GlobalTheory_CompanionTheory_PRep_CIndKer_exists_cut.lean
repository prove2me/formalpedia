-- Prove2me | Theorems.hex_4b.hex_2a.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_exists_cut
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.exists_cut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:18.833434+00:00
-- url     : https://prove2.me/theorems/4b2a2e4c-3fcb-590e-bc4e-82c47a707326
-- title:
--   CInd Ker: exists cut
-- statement:
--   The CInd Ker construction uses the exists cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L14-L49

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

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.exists_cut (H : Subgroup G)
    (hbasis : ∀ O : Set G, O ∈ 𝓝 (1 : G) → ∃ K : Subgroup G, IsOpen (K : Set G) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (σ : Representation ℂ H W) (S : Set G) (hl : ∀ h ∈ H, ∀ g, h * g ∈ S ↔ g ∈ S)
    (K₀ : Subgroup G) (hK₀ : IsOpen (K₀ : Set G)) (hr : ∀ k ∈ K₀, ∀ g, g * k ∈ S ↔ g ∈ S)
    (v : cIndSpace H σ) : ∃ w : cIndSpace H σ, ∀ g, w.1.1.1 g = S.indicator v.1.1.1 g := by sorry
