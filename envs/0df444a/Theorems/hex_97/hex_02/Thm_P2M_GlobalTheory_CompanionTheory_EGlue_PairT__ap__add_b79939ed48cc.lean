-- Prove2me | Theorems.hex_97.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__add_b79939ed48cc
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__add_b79939ed48cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:43.629646+00:00
-- url     : https://prove2.me/theorems/9702e31a-69ac-52a6-845a-a88ab227856f
-- title:
--   P2 M Global Theory Companion Theory EGlue Pair T  ap  add b79939ed48cc: P2 M Global Theory Companion Theory EGlue Pair T  ap  add b79939ed48cc
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Pair T  ap  add b79939ed48cc construction uses the P2 M Global Theory Companion Theory EGlue Pair T  ap  add b79939ed48cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L32-L40

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Definitions.hex_23.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSecondStep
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.PairT₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)} {F G : H E a b → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__add_b79939ed48cc (hS : PairSlices) (T : Sm E b →ₗ[ℂ] Sm E b) (hF : F ∈ pairSpace U₁ U₂)
    (hG : G ∈ pairSpace U₁ U₂) : ap₂ T (F + G) = ap₂ T F + ap₂ T G := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«PairT₂».«ap₂_add» := P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__add_b79939ed48cc
