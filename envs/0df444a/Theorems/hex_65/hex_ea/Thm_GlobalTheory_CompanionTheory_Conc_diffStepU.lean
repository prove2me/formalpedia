-- Prove2me | Theorems.hex_65.hex_ea.Thm_GlobalTheory_CompanionTheory_Conc_diffStepU
-- name    : GlobalTheory.CompanionTheory.Conc.diffStepU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:42.692535+00:00
-- url     : https://prove2.me/theorems/65ea4b5f-b77d-57cc-b944-01502cd4c1b5
-- title:
--   Conc: diff Step U
-- statement:
--   The Conc construction uses the diff Step U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundOfArchimedeanLipschitz.lean#L19-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundOfArchimedeanLipschitz.lean#L19-L93

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_8c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExpDivExpEq
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundOfArchimedeanLipschitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open scoped NumberField.AdeleRing Pointwise
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc
open PositivityTheory.Rg.Rs.diffstep

theorem GlobalTheory.CompanionTheory.Conc.diffStepU (K : Type) [Field K] [NumberField K] (n : ℕ) (ι : Type)
    (f₀ f₁ : ι → AdelicGLn.AdelicGL K n → ℂ) (m : ℕ → ℝ) (r : ℕ) (hr : 0 < r) (hrn : r < n) (hN : UFam f₁)
    (hlip' : ∀ R : ℝ, ∃ (Q₀ : Set (AdelicGLn.AdelicGL K n)) (C : ℝ), IsCompact Q₀ ∧ 0 ≤ C ∧
      ∀ i g (Y : ArchMatrix K n) (M : ℝ), Y * Y = 0 → ‖Y‖ ≤ R →
        (∀ q ∈ Q₀, ‖f₀ i (g * q)‖ ≤ M) → ‖f₁ i (g * CuspidalSpectrum.archExp Y) - f₁ i g‖ ≤ C * ‖Y‖ * M)
    (hB : UBnd f₀ m) :
    UBnd (fun i g => f₁ i g - An.ctn r (f₁ i) g) (Function.update m r (m r - 1)) := by sorry
