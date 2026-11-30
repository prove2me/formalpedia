-- Prove2me | Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:58:03.445617+00:00
-- url     : https://prove2.me/theorems/d57eb762-f980-4cb5-82ee-c7968b803148
-- title:
--   Has Deg: unique
-- statement:
--   The Has Deg construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L112-L114

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.unique (hξ : IsCptGen ξ) (h : Γ.HasDeg L d) (h' : Γ.HasDeg L d') : d = d' := by sorry
