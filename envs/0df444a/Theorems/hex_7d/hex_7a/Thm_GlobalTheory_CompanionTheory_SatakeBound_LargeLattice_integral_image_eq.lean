-- Prove2me | Theorems.hex_7d.hex_7a.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_integral_image_eq
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.integral_image_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:00.307761+00:00
-- url     : https://prove2.me/theorems/7d7a9783-88bd-5ee0-a513-755478384b9f
-- title:
--   Large Lattice: integral image eq
-- statement:
--   The Large Lattice construction uses the integral image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L240-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L240-L350

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.integral_image_eq (hL0 : L0) (hL1 : L1) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ψ : AddChar F ℂ) (hψ : PsiOK ψ) {k c : ℕ} {f : (Fin (k + 1) → F) → ℂ} (hfc : Continuous f)
    (hf : ∀ h : GL (Fin (k + 1)) F, Div (c + 1) ((h : Matrix (Fin (k + 1)) (Fin (k + 1)) F) - 1) →
      ∀ x, f ((h : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) = f x)
    (g : GL (Fin (k + 1)) F)
    (hg : Div (c + 1) ((g⁻¹ : GL (Fin (k + 1)) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    {M : ℕ}
    (hM : (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) '' lat F (k + 1) 0 ⊆
      lat F (k + 1) M) :
    ∫ x in (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) '' lat F (k + 1) 0,
        ψ (-x (Fin.last k)) * f x ∂(Measure.pi fun _ => μ) =
      ∫ x in lat F (k + 1) M, ψ (-x (Fin.last k)) * f x ∂(Measure.pi fun _ => μ) := by sorry
