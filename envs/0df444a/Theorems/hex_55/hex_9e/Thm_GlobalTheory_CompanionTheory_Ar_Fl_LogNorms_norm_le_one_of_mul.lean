-- Prove2me | Theorems.hex_55.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_norm_le_one_of_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_le_one_of_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:24.77215+00:00
-- url     : https://prove2.me/theorems/559ed2d4-a756-4fa1-8dc3-6d6ec8fe5ac7
-- title:
--   Log Norms: norm le one of mul
-- statement:
--   The Log Norms construction uses the norm le one of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_le_one_of_mul {k : Type} [Field k] (p : ℕ) [Fact p.Prime] (ι : k →+* ℂ_[p])
    {x : k} {n : ℤ} {a : 𝓞 k} (ha : (a : k) = n * x) (hp : ¬ (p : ℤ) ∣ n) : ‖ι x‖ ≤ 1 := by sorry
