-- Prove2me | Theorems.hex_4a.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__eq_a6bbf4d95746
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__eq_a6bbf4d95746
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:02:50.176401+00:00
-- url     : https://prove2.me/theorems/4af031ea-0aed-56e5-ac40-cdb0b9d248fb
-- title:
--   P2 M Global Theory Companion Theory EGlue Pair T  sl  eq a6bbf4d95746: P2 M Global Theory Companion Theory EGlue Pair T  sl  eq a6bbf4d95746
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Pair T  sl  eq a6bbf4d95746 construction uses the P2 M Global Theory Companion Theory EGlue Pair T  sl  eq a6bbf4d95746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L17-L21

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

theorem P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__eq_a6bbf4d95746 {F : H E a b → ℂ} {m : GA E a} {φ : Sm E b} (h : φ.1 = fun x => F (m, x)) : sl₂ F m = φ := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«PairT₂».«sl₂_eq» := P2M_GlobalTheory_CompanionTheory_EGlue_PairT__sl__eq_a6bbf4d95746
