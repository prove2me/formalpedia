-- Prove2me | Theorems.hex_59.hex_54.Thm_GlobalTheory_CompanionTheory_WhNe_inner_eq
-- name    : GlobalTheory.CompanionTheory.WhNe.inner_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:28.728187+00:00
-- url     : https://prove2.me/theorems/59540635-652c-5d85-bf7b-fba618513ebd
-- title:
--   Wh Ne: inner eq
-- statement:
--   The Wh Ne construction uses the inner eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L92-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L92-L110

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhNe.inner_eq (ψ : AddChar F Circle) (hψ : IsStd ψ) {n : ℕ} {h : Fˣ}
    (hh : h ∈ unitFiltrationUnits F n) :
    (∫ x, (valBall F 0 : Set F).indicator (fun _ => (1 : ℂ)) ((h : F) * x) * (ψ (-x) : ℂ)
      ∂selfDualMeasure ψ) = 1 := by sorry
