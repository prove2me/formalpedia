-- Prove2me | Theorems.hex_50.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Rotate_rotate_exists
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.rotate_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:29:53.396484+00:00
-- url     : https://prove2.me/theorems/50a75d8e-1b06-5a2c-8ca9-1eda804aa988
-- title:
--   Rotate: rotate exists
-- statement:
--   The Rotate construction uses the rotate exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L292-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTranslatedRiemannLattice.lean#L292-L300

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b0.hex_b7.Def_GroundTheory_HeightsAndTheta_Theta_CMDatum
import Definitions.hex_4d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.rotate_exists (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type)
    [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (R : RiemLat E g Λ)
    (a ai : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ) (hform : R.form = F.form) (hone : ∀ τ, a τ * ai τ = 1)
    (ha : ∀ τ, (a τ)ᴴ * C.gr τ * a τ = C.gr τ) :
    ∃ R' : RiemLat E g Λ, R'.form = R.form ∧ R'.B = R.B ∧ (∀ x, R'.P x = C.perExt R fun τ => ai τ *ᵥ C.vec x τ) ∧
      ∀ A, C.IsAdapted R A → C.IsAdapted R' fun τ => a τ * A τ := by sorry
