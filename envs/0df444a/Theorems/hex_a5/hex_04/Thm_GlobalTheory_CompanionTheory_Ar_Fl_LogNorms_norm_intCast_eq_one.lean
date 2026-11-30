-- Prove2me | Theorems.hex_a5.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_norm_intCast_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_intCast_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:31.616046+00:00
-- url     : https://prove2.me/theorems/a5040940-d4f4-46aa-ac4f-ee003aaba536
-- title:
--   Log Norms: norm int Cast eq one
-- statement:
--   The Log Norms construction uses the norm int Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L13-L17

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LogNorms

theorem GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_intCast_eq_one (p : ℕ) [hp : Fact p.Prime] {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    ‖(z : ℂ_[p])‖ = 1 := by sorry
