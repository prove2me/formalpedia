-- Prove2me | Theorems.hex_97.hex_a8.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__rt_mem_dd1d932681be
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_PairT__rt_mem_dd1d932681be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:57.750555+00:00
-- url     : https://prove2.me/theorems/97a8383d-0d2f-5378-b7b5-f582c80998a7
-- title:
--   P2 M Global Theory Companion Theory EGlue Pair T  rt mem dd1d932681be: P2 M Global Theory Companion Theory EGlue Pair T  rt mem dd1d932681be
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Pair T  rt mem dd1d932681be construction uses the P2 M Global Theory Companion Theory EGlue Pair T  rt mem dd1d932681be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L80-L88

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

theorem P2M_GlobalTheory_CompanionTheory_EGlue_PairT__rt_mem_dd1d932681be (hU : IsStable U₂) (hF : F ∈ pairSpace U₁ U₂) (g : Hf E a b) :
    (fun y => F (y * finH g)) ∈ pairSpace (⊤ : Submodule ℂ (Sm E a)) U₂ := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«PairT₂».«rt_mem» := P2M_GlobalTheory_CompanionTheory_EGlue_PairT__rt_mem_dd1d932681be
