-- Prove2me | Theorems.hex_b1.hex_11.Thm_GlobalTheory_CompanionTheory_WhittakerPsi_whittaker_upper_unipotent_equivariance
-- name    : GlobalTheory.CompanionTheory.WhittakerPsi.whittaker_upper_unipotent_equivariance
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:24.446757+00:00
-- url     : https://prove2.me/theorems/b1119fdb-d242-56fa-acbd-1306a4fc449b
-- title:
--   Whittaker Psi: whittaker upper unipotent equivariance
-- statement:
--   The Whittaker Psi construction uses the whittaker upper unipotent equivariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L30-L53

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerPsi.whittaker_upper_unipotent_equivariance (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (φ : (Fin 2 → F) → ℂ) (x : F)
    (g : GL (Fin 2) F) :
    W2 ψ μ₁ μ₂ φ (uni2 x * g) = (ψ x : ℂ) * W2 ψ μ₁ μ₂ φ g := by sorry
