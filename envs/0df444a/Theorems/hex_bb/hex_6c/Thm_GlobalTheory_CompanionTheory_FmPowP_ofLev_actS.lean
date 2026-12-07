-- Prove2me | Theorems.hex_bb.hex_6c.Thm_GlobalTheory_CompanionTheory_FmPowP_ofLev_actS
-- name    : GlobalTheory.CompanionTheory.FmPowP.ofLev_actS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:25.783856+00:00
-- url     : https://prove2.me/theorems/bb6cda04-ca67-5bf4-a528-b951c36b57e0
-- title:
--   Fm Pow P: of Lev act S
-- statement:
--   The Fm Pow P construction uses the of Lev act S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L330-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactMaximalPairPlace.lean#L330-L359

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem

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
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.FmPowP.ofLev_actS (hAct : ActAlg) (hId : ActIdem) {S : Set (Pl E)} (hS : IsSection S)
    {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw a w × GLw b w)} (hU₁ : IsLev U₁) (hU₂ : IsLev U₂)
    {ι₁ ι₂ φ₁ φ₂ : ∀ w : Pl E, LF a b w} (hι₁ : IsTestP ι₁) (hι₂ : IsTestP ι₂) (hφ₁ : IsTestP φ₁) (hφ₂ : IsTestP φ₂)
    (h₁ : ∀ w, ι₁ w = idem (U₁ w)) (h₂ : ∀ w, ι₂ w = idem (U₂ w)) {v : Pl E} (hv : v ∈ S)
    (hbi : ∀ u ∈ U₁ v, ∀ g, φ₁ v (u * g) = φ₁ v g) {G : H E a b → ℂ} (hG : OfLev S U₁ U₂ G) :
    OfLev S U₁ U₂ (actP v (φ₁ v) G) := by sorry
