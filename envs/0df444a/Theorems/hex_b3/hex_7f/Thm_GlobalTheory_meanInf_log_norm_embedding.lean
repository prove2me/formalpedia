-- Prove2me | Theorems.hex_b3.hex_7f.Thm_GlobalTheory_meanInf_log_norm_embedding
-- name    : GlobalTheory.meanInf_log_norm_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:15:26.007487+00:00
-- url     : https://prove2.me/theorems/b37fff14-5d07-588b-a5c7-35be774603bf
-- title:
--   Global Theory: mean Inf log norm embedding
-- statement:
--   The Global Theory construction uses the mean Inf log norm embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanInfLogNormEmbeddingEqLogNormDiv.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanInfLogNormEmbeddingEqLogNormDiv.lean#L9-L25

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanInfLogNormEmbeddingEqLogNormDiv
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
open GlobalTheory

theorem GlobalTheory.meanInf_log_norm_embedding (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (a : K) (ha : a ≠ 0) :
    Formalism.PairingDivisionLocalBalance.meanInf K (fun v => Real.log ‖v.embedding a‖) = Real.log |((Algebra.norm ℚ a : ℚ) : ℝ)| / Module.finrank ℚ K := by sorry
