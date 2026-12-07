-- Prove2me | Theorems.hex_76.hex_19.Thm_GlobalTheory_CompanionTheory_WhittakerSmooth_whittaker_invariant_under_fixing_subgroup
-- name    : GlobalTheory.CompanionTheory.WhittakerSmooth.whittaker_invariant_under_fixing_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:28.143215+00:00
-- url     : https://prove2.me/theorems/76191999-edeb-534c-a571-9c0702da5f9d
-- title:
--   Whittaker Smooth: whittaker invariant under fixing subgroup
-- statement:
--   The Whittaker Smooth construction uses the whittaker invariant under fixing subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothness.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothness.lean#L15-L31

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_3c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothOfTranslationLaw
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerSmooth.whittaker_invariant_under_fixing_subgroup (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (φ : (Fin 2 → F) → ℂ)
    (u : GL (Fin 2) F) (hφ : GodementSectionLocal.rightTranslate u φ = φ)
    (hμ : μ₂ (GeneralLinearGroup.det u) = 1)
    (hm : GodementSectionLocal.modPow ((GeneralLinearGroup.det u : Fˣ) : F) (1 / 2) = 1)
    (g : GL (Fin 2) F) : W2 ψ μ₁ μ₂ φ (g * u) = W2 ψ μ₁ μ₂ φ g := by sorry
