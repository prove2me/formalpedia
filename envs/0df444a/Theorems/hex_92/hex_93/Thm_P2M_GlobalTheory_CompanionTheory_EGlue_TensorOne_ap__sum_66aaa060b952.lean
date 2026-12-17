-- Prove2me | Theorems.hex_92.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__sum_66aaa060b952
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__sum_66aaa060b952
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:41.752434+00:00
-- url     : https://prove2.me/theorems/92934540-e5db-5e88-a6c3-348ba4e3d06f
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One ap  sum 66aaa060b952: P2 M Global Theory Companion Theory EGlue Tensor One ap  sum 66aaa060b952
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One ap  sum 66aaa060b952 construction uses the P2 M Global Theory Companion Theory EGlue Tensor One ap  sum 66aaa060b952 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L126-L135

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__sum_66aaa060b952 (hS : PairSlices) (T : Sm E a →ₗ[ℂ] Sm E a) {κ : Type} (s : Finset κ) (G : κ → H E a b → ℂ)
    (hG : ∀ k ∈ s, G k ∈ pairSpace U₁ U₂) : ap₁ T (∑ k ∈ s, G k) = ∑ k ∈ s, ap₁ T (G k) := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«ap₁_sum» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__sum_66aaa060b952
