-- Prove2me | Theorems.hex_78.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_PositionTest_exists_factor_level__904d3a75ebf8
-- name    : P2M_GlobalTheory_CompanionTheory_PositionTest_exists_factor_level__904d3a75ebf8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:40:33.024485+00:00
-- url     : https://prove2.me/theorems/784b2b7f-ed6e-5160-a0c9-07a6d9ad9890
-- title:
--   P2 M Global Theory Companion Theory Position Test exists factor level  904d3a75ebf8: P2 M Global Theory Companion Theory Position Test exists factor level  904d3a75ebf8
-- statement:
--   The P2 M Global Theory Companion Theory Position Test exists factor level  904d3a75ebf8 construction uses the P2 M Global Theory Companion Theory Position Test exists factor level  904d3a75ebf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLevelSubgroupsExist.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLevelSubgroupsExist.lean#L38-L59

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_58.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorLevelSubgroupsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PositionTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_PositionTest_exists_factor_level__904d3a75ebf8 {S : Set (Pl E)} {φ₁ φ₂ : ∀ w : Pl E, LF a b w} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) :
    ∃ L : ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl),
      (∀ i, IsOpen (L i : Set (GLw a i.pl × GLw b i.pl))) ∧ (∀ᶠ i in cofinite, L i = K2 a b i.pl) ∧
      (∀ i, ∀ k ∈ L i, ∀ x, sf φ₁ φ₂ i (x * k) = sf φ₁ φ₂ i x) ∧
      (∀ i : Slot S, HasCompactSupport (sf φ₁ φ₂ i)) ∧
      ∀ᶠ i : Slot S in cofinite, sf φ₁ φ₂ i = (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«PositionTest».«exists_factor_level₂» := P2M_GlobalTheory_CompanionTheory_PositionTest_exists_factor_level__904d3a75ebf8
