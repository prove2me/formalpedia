-- Prove2me | Theorems.hex_bd.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_mem_pow
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.ev_mem_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:11:48.214204+00:00
-- url     : https://prove2.me/theorems/bd877ddc-ca7f-4394-a7e6-f3428c2fd1ba
-- title:
--   Cl Sch: ev mem pow
-- statement:
--   The Cl Sch construction uses the ev mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L254-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L254-L256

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

theorem GlobalTheory.CompanionTheory.Ar.ClSch.ev_mem_pow {n : ℕ} {a : rees o x} (ha : a ∈ grading o x n) : ev a ∈ coordSpan o x ^ n := by sorry
