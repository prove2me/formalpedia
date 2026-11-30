-- Prove2me | Theorems.hex_a2.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_exists_line_curve_int
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:29.559784+00:00
-- url     : https://prove2.me/theorems/a2f75163-cc27-45fa-9faa-e312d292ae4c
-- title:
--   Fib Line: exists line curve int
-- statement:
--   The Fib Line construction uses the exists line curve int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L343-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L343-L348

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve_int (p : ℕ) [Fact p.Prime] :
    ∃ ξ : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 1) ℤ))) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) ℤ), IsCptGen ξ ∧
      ∃ Γ : FibreCurve ξ (algebraMap ℤ _ (p : ℤ)), ∀ d : ℕ, ∃ L : Lat ξ (FractionRing (MvPolynomial (Fin 1) ℤ)),
        L.IsVB 1 ⊤ ∧ (∀ n : ℤ, Γ.HasDeg L n ↔ n = d) ∧ (d ≠ 0 → ¬ NumTrivMod L (algebraMap ℤ _ (p : ℤ))) := by sorry
