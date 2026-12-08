-- Prove2me | Theorems.hex_87.hex_88.Thm_GlobalTheory_CompanionTheory_CutOff_cut_of
-- name    : GlobalTheory.CompanionTheory.CutOff.cut_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:24:38.970139+00:00
-- url     : https://prove2.me/theorems/87884bf1-c629-5310-8573-6c26cd73ea5b
-- title:
--   Cut Off: cut of
-- statement:
--   The Cut Off construction uses the cut of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportEtaOf.lean#L344-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportEtaOf.lean#L344-L509

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_2f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicLatticeOpenCompactStatement
import Definitions.hex_a2.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompactStatement
import Definitions.hex_dd.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBoundStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Definitions.hex_bd.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairingStatement
import Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
import Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.CutOff.cut_of (h0 : PositivityTheory.jumpWindows.G0) (h4 : S4) (h8 : S8) (hk : 1 ≤ k) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ)
    {S : Finset (Pl E)} (hS : ∀ w, w ∉ S → Cond ψ w) {U C₀ : Set (GA E k)} (hC : IsCompact C₀) (hCU : C₀ ⊆ U)
    {φ : XB E k} (hφ : SmV (repI E k) φ) {b : (Fin k → Cinf E) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hb0 : ∀ x, 0 ≤ b x) (hbe : 0 < b (eRow _ k)) (hbz : b 0 = 0)
    (hbu : ∀ x ∈ tsupport b, IsUnit (lastEnt x)) {B : ∀ w : Pl E, AddSubgroup (w.adicCompletion E)}
    (hBo : ∀ w ∈ S, IsOpen (B w : Set (w.adicCompletion E)))
    (hBI : ∀ w ∈ S, (B w : Set (w.adicCompletion E)) ⊆ (Formalism.UG.Ov E w : Set (w.adicCompletion E)))
    (hBu : ∀ w ∈ S, ∀ t : Fin k → w.adicCompletion E, (∀ i, t i - eRow _ k i ∈ B w) →
      IsUnit (lastEnt t) ∧ repW k w (rowGL t) φ = φ)
    (hsm : ∀ y, etaOf b (latS S B : Set (Af E)) y ≠ 0 → sOf S y ∈ C₀) :
    Cut ψ S U φ (etaOf b (latS S B : Set (Af E))) (sOf S) := by sorry
