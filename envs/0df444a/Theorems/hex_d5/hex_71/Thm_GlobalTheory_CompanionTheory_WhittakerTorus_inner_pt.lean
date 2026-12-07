-- Prove2me | Theorems.hex_d5.hex_71.Thm_GlobalTheory_CompanionTheory_WhittakerTorus_inner_pt
-- name    : GlobalTheory.CompanionTheory.WhittakerTorus.inner_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:28.183581+00:00
-- url     : https://prove2.me/theorems/d571e4e3-8f5f-5a9c-bdce-157d1f408948
-- title:
--   Whittaker Torus: inner pt
-- statement:
--   The Whittaker Torus construction uses the inner pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean#L33-L54

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerTorus.inner_pt (ψ : AddChar F Circle) (f g : F → ℂ) (a h : Fˣ) :
    mp h 1 * ∫ x, pt f g (![(h : F), h * x] ᵥ* ((dg2 a (1 : Fˣ) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
        (ψ (-x) : ℂ) ∂selfDualMeasure ψ =
      f ((h : F) * a) * localFourier (selfDualMeasure ψ) ψ g (-((h⁻¹ : Fˣ) : F)) := by sorry
