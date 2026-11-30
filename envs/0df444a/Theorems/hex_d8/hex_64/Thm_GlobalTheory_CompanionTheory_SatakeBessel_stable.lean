-- Prove2me | Theorems.hex_d8.hex_64.Thm_GlobalTheory_CompanionTheory_SatakeBessel_stable
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:00.297059+00:00
-- url     : https://prove2.me/theorems/d864de9f-1b54-5f26-a201-d6fb55256520
-- title:
--   Satake Bessel: stable
-- statement:
--   The Satake Bessel construction uses the stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L212-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L212-L244

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.SatakeBessel.stable (hL2 : L2) (hψ : PsiOK ψ) (f : (Fin (0 + 1) → F) → ℂ) (c' : ℕ)
    (ht : ∀ x y, (∀ i, ∃ t ∈ 𝒪[F], y i = (uniformizer F : F) ^ c' * t) → f (x + y) = f x)
    (hu : ∀ e : (𝒪[F])ˣ, ∀ x, f (fun i => ((e : 𝒪[F]) : F) * x i) = f x) (M : ℕ) (hM : 1 ≤ M) :
    ∫ x in lat F (0 + 1) M, ψ (-x (Fin.last 0)) * f x ∂(Measure.pi fun _ => μ) =
      ∫ x in lat F (0 + 1) 1, ψ (-x (Fin.last 0)) * f x ∂(Measure.pi fun _ => μ) := by sorry
