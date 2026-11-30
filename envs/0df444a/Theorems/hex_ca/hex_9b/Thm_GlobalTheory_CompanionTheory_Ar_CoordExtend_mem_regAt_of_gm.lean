-- Prove2me | Theorems.hex_ca.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_mem_regAt_of_gm
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.mem_regAt_of_gm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:13:15.208794+00:00
-- url     : https://prove2.me/theorems/ca9bc685-2d6b-4199-81dc-5d75eee379cf
-- title:
--   Coord Extend: mem reg At of gm
-- statement:
--   The Coord Extend construction uses the mem reg At of gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L36-L38

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.mem_regAt_of_gm {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : X} {h : genPt ξ ⤳ p}
    (s : X.presheaf.stalk p) : gm ξ h s ∈ regAt ξ ⟨p, h⟩ := by sorry
