-- Prove2me | Theorems.hex_d0.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_not_hasDeg_bot
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.not_hasDeg_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:47:14.720701+00:00
-- url     : https://prove2.me/theorems/d0ecd301-afbd-4f03-ac27-7db78a3ba0ba
-- title:
--   Fibre Curve: not has Deg bot
-- statement:
--   The Fibre Curve construction uses the not has Deg bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L159-L160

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.not_hasDeg_bot (d : ℤ) : ¬ Γ.HasDeg (fun _ => ⊥) d := by sorry
