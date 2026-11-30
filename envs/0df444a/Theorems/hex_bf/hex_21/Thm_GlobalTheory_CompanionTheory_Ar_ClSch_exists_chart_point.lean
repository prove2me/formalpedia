-- Prove2me | Theorems.hex_bf.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_exists_chart_point
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.exists_chart_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:11.722994+00:00
-- url     : https://prove2.me/theorems/bf21dea7-3384-5be0-8d1e-3bd3346ec088
-- title:
--   Cl Sch: exists chart point
-- statement:
--   The Cl Sch construction uses the exists chart point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L671-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L671-L689

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.exists_chart_point (q : Proj (grading o x)) :
    ∃ (c : κ) (hc : x c ≠ 0) (p : Spec (.of (Away (grading o x) (coord (o := o) (x := x) c)))),
      Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos p = q := by sorry
