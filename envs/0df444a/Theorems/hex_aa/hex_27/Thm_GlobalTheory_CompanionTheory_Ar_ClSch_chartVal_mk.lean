-- Prove2me | Theorems.hex_aa.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_mk
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:10:43.330525+00:00
-- url     : https://prove2.me/theorems/aa27e972-cf5c-4de2-bbb8-00a5c6a6d9cb
-- title:
--   Cl Sch: chart Val mk
-- statement:
--   The Cl Sch construction uses the chart Val mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L174-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L174-L187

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_mk {g : rees o x} (hu : IsUnit (ev g)) {d : ℕ} (hg : g ∈ grading o x d) (n : ℕ)
    (a : rees o x) (ha : a ∈ grading o x (n • d)) :
    chartVal g hu (Away.mk (grading o x) hg n a ha) * ev g ^ n = ev a := by sorry
