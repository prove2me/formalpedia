-- Prove2me | Theorems.hex_4e.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_exists_quot
-- name    : GlobalTheory.CompanionTheory.Ar.Br.Dd.exists_quot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:17:37.167103+00:00
-- url     : https://prove2.me/theorems/4e3b8e9c-145c-51ce-9494-e3a6c53d76cc
-- title:
--   Dd: exists quot
-- statement:
--   The Dd construction uses the exists quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LocalValuationLogNormsExistence.lean#L195-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LocalValuationLogNormsExistence.lean#L195-L203

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem GlobalTheory.CompanionTheory.Ar.Br.Dd.exists_quot (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I ≠ 0) {l : ℕ} (hl : l.Prime)
    (hd : l ∣ Ideal.absNorm I) : ∃ x : 𝓞 K ⧸ I, x ≠ 0 ∧ (l : 𝓞 K ⧸ I) * x = 0 := by sorry
