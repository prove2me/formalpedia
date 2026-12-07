-- Prove2me | Theorems.hex_51.hex_f1.Thm_GlobalTheory_CompanionTheory_LFSmooth_exists_openSubgroup_invariant
-- name    : GlobalTheory.CompanionTheory.LFSmooth.exists_openSubgroup_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:38.716694+00:00
-- url     : https://prove2.me/theorems/51f180c8-87a0-5c99-98bf-2a13e73a09da
-- title:
--   LFSmooth: exists open Subgroup invariant
-- statement:
--   The LFSmooth construction uses the exists open Subgroup invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerSmooth.lean#L30-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerSmooth.lean#L30-L66

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_20.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.LFS
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSmooth.exists_openSubgroup_invariant {Φ : Matrix (Fin 2) (Fin 3) F → ℂ}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ∃ U : OpenSubgroup (GL (Fin 3) F), (∀ u ∈ U, u ∈ GLnLocal.integralGL F 3) ∧
      ∀ u ∈ U, ∀ X : Matrix (Fin 2) (Fin 3) F,
        Φ (X * (u : Matrix (Fin 3) (Fin 3) F)) = Φ X := by sorry
