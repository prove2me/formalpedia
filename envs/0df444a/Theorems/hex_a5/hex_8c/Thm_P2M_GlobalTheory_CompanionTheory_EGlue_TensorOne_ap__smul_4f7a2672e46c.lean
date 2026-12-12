-- Prove2me | Theorems.hex_a5.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__smul_4f7a2672e46c
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__smul_4f7a2672e46c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:01:07.183855+00:00
-- url     : https://prove2.me/theorems/a58c5d5d-0f27-5327-b49b-0a950b3cb625
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One ap  smul 4f7a2672e46c: P2 M Global Theory Companion Theory EGlue Tensor One ap  smul 4f7a2672e46c
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One ap  smul 4f7a2672e46c construction uses the P2 M Global Theory Companion Theory EGlue Tensor One ap  smul 4f7a2672e46c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L110-L118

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

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__smul_4f7a2672e46c (hS : PairSlices) (T : Sm E a →ₗ[ℂ] Sm E a) {F : H E a b → ℂ} (hF : F ∈ pairSpace U₁ U₂) (c : ℂ) :
    ap₁ T (c • F) = c • ap₁ T F := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«ap₁_smul» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_ap__smul_4f7a2672e46c
