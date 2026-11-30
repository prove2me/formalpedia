-- Prove2me | Theorems.hex_63.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_finite_support
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.finite_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:16:48.859218+00:00
-- url     : https://prove2.me/theorems/631a384a-23c9-4ceb-b902-53e0dbb3be6d
-- title:
--   Fibre Curve: finite support
-- statement:
--   The Fibre Curve construction uses the finite support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L62-L64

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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
attribute [instance] FibreCurve.fk FibreCurve.fκ FibreCurve.alg
open GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
open ProjectiveLinePlaces
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ϖ : Ω} (Γ : FibreCurve ξ ϖ) {L L' M : Lat ξ Ω} {d d' : ℤ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.finite_support {g : Γ.C.I → Γ.κ} (hg : {i | Γ.C.v i (g i) ≠ 1}.Finite) :
    Function.HasFiniteSupport fun i => (Γ.C.w i : ℤ) * (-WithZero.log (Γ.C.v i (g i))) := by sorry
