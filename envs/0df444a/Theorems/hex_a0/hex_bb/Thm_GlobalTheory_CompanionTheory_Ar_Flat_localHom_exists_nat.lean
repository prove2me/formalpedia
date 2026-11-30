-- Prove2me | Theorems.hex_a0.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_localHom_exists_nat
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.localHom_exists_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:47.314886+00:00
-- url     : https://prove2.me/theorems/a0bb2e13-4f08-49ba-8aa4-df7239bd4f43
-- title:
--   Flat: local Hom exists nat
-- statement:
--   The Flat construction uses the local Hom exists nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealSheafComapIdealAffineOpenOfIsAffine.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealSheafComapIdealAffineOpenOfIsAffine.lean#L57-L62

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [CommGroup A]
  {ρ : ℝ} {e₀ : V → A}

theorem GlobalTheory.CompanionTheory.Ar.Flat.localHom_exists_nat (hρ : 0 < ρ) (r : ℝ) : ∃ N : ℕ, 0 < N ∧ r < N * ρ := by sorry
