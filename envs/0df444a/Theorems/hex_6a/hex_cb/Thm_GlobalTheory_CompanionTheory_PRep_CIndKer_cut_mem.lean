-- Prove2me | Theorems.hex_6a.hex_cb.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_cut_mem
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.cut_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:17.364613+00:00
-- url     : https://prove2.me/theorems/6acbbd8b-760e-5902-806d-69cd5e4e0b7d
-- title:
--   CInd Ker: cut mem
-- statement:
--   The CInd Ker construction uses the cut mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L51-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L51-L100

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

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.cut_mem (H U : Subgroup G)
    (hbasis : ∀ O : Set G, O ∈ 𝓝 (1 : G) → ∃ K : Subgroup G, IsOpen (K : Set G) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (σ : Representation ℂ H W) (S : Set G) (hl : ∀ h ∈ H, ∀ g, h * g ∈ S ↔ g ∈ S)
    (K₀ : Subgroup G) (hK₀ : IsOpen (K₀ : Set G)) (hr : ∀ k ∈ K₀, ∀ g, g * k ∈ S ↔ g ∈ S)
    (hu : ∀ u ∈ U, ∀ g, g * u ∈ S ↔ g ∈ S) (y : cIndSpace H σ)
    (hy : y ∈ twKer (cInd H σ) U 1) :
    ∃ z ∈ twKer (cInd H σ) U 1, ∀ g, z.1.1.1 g = S.indicator y.1.1.1 g := by sorry
