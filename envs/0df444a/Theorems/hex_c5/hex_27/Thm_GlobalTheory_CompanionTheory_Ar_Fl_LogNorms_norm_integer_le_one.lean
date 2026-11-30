-- Prove2me | Theorems.hex_c5.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_norm_integer_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_integer_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:18.546199+00:00
-- url     : https://prove2.me/theorems/c527217e-e471-4045-96d4-4b4f20e7defa
-- title:
--   Log Norms: norm integer le one
-- statement:
--   The Log Norms construction uses the norm integer le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L9-L11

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.norm_integer_le_one (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (ι : k →+* ℂ_[p])
    (a : 𝓞 k) : ‖ι (a : k)‖ ≤ 1 := by sorry
