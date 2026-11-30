-- Prove2me | Theorems.hex_9e.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_fromZero
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_fromZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:30.397227+00:00
-- url     : https://prove2.me/theorems/9eb7f582-1fae-4cda-8d3c-9be39a9db431
-- title:
--   Cl Sch: chart Val from Zero
-- statement:
--   The Cl Sch construction uses the chart Val from Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L718-L726
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L718-L726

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

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_fromZero {g : rees o x} (hu : IsUnit (ev g)) (a : grading o x 0) :
    chartVal g hu (fromZeroRingHom (grading o x) _ a) = ev (a : rees o x) := by sorry
