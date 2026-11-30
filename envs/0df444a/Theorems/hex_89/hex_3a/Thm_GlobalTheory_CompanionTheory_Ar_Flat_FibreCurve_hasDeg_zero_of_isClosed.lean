-- Prove2me | Theorems.hex_89.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_hasDeg_zero_of_isClosed
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.hasDeg_zero_of_isClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:16:59.139358+00:00
-- url     : https://prove2.me/theorems/893aa182-735f-4fa7-bb5a-45831adaca28
-- title:
--   Fibre Curve: has Deg zero of is Closed
-- statement:
--   The Fibre Curve construction uses the has Deg zero of is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L151-L157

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
variable {Γ}
variable (Γ)

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.hasDeg_zero_of_isClosed (hc : IsClosed ({centre Γ.η} : Set X)) {e : Ω}
    (he : L.IsGenAt ⟨centre Γ.η, Γ.η_spec⟩ e) : Γ.HasDeg L 0 := by sorry
