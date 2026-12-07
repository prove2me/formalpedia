-- Prove2me | Theorems.hex_b4.hex_bf.Thm_GlobalTheory_CompanionTheory_ParCocompact_hermFam_nondeg
-- name    : GlobalTheory.CompanionTheory.ParCocompact.hermFam_nondeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:14.851484+00:00
-- url     : https://prove2.me/theorems/b4bfe0c0-046e-57f3-b4c3-28743bc7772b
-- title:
--   Par Cocompact: herm Fam nondeg
-- statement:
--   The Par Cocompact construction uses the herm Fam nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianFamilyAnisotropicJoint.lean#L60-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianFamilyAnisotropicJoint.lean#L60-L78

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_b3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact

theorem GlobalTheory.CompanionTheory.ParCocompact.hermFam_nondeg : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ)
    (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ ξ : Fin n → E,
    (∀ j, hE σ (hermFam σ J X Y j) ξ ξ = 0) → ξ = 0 := by sorry
