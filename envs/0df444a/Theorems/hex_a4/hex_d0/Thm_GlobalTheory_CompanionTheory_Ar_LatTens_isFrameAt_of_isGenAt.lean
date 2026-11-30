-- Prove2me | Theorems.hex_a4.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_LatTens_isFrameAt_of_isGenAt
-- name    : GlobalTheory.CompanionTheory.Ar.LatTens.isFrameAt_of_isGenAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:07:00.601295+00:00
-- url     : https://prove2.me/theorems/a4d09fe1-0231-4e50-b6a4-32eaecd889d3
-- title:
--   Lat Tens: is Frame At of is Gen At
-- statement:
--   The Lat Tens construction uses the is Frame At of is Gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeTensorPowerLineBundle.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeTensorPowerLineBundle.lean#L74-L77

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d2.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.LatTens
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.LatTens.isFrameAt_of_isGenAt {Λ : Lat ξ Ω} {c : Ω} {p : Cpt ξ} (h : Λ.IsGenAt p c) :
    Λ.IsFrameAt (fun _ : Fin 1 => c) p := by sorry
