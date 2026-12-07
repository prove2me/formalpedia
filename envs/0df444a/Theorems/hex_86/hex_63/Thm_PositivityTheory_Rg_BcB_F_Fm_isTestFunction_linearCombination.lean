-- Prove2me | Theorems.hex_86.hex_63.Thm_PositivityTheory_Rg_BcB_F_Fm_isTestFunction_linearCombination
-- name    : PositivityTheory.Rg.BcB.F.Fm.isTestFunction_linearCombination
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:25.199851+00:00
-- url     : https://prove2.me/theorems/8663735f-bbe9-5a31-8f6b-7287b7d17493
-- title:
--   Fm: is Test Function linear Combination
-- statement:
--   The Fm construction uses the is Test Function linear Combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/DoubleSumFinprodFactor.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/DoubleSumFinprodFactor.lean#L31-L46

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Fm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.F.Fm.isTestFunction_linearCombination {J : Type} [Fintype J] [Nonempty J] (T : J → ∀ w : Pl E, LF a b w)
    (hT : ∀ j, IsTestP (T j)) (φ : ∀ w : Pl E, LF a b w)
    (hφ : ∀ w, ∃ (ι : Type) (_ : Fintype ι) (j : ι → J) (c : ι → ℂ), φ w = ∑ i, c i • T (j i) w)
    (hc : ∀ᶠ w in cofinite, φ w = ((K2 a b w : Subgroup _) : Set _).indicator 1) : IsTestP φ := by sorry
