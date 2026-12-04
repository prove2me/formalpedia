-- Prove2me | Theorems.hex_9e.hex_e8.Thm_GlobalTheory_ScalarSigmaBasis_trace_sig
-- name    : GlobalTheory.ScalarSigmaBasis.trace_sig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:30:02.354914+00:00
-- url     : https://prove2.me/theorems/9ee87019-cdc3-59a5-8e50-f01f5eec8723
-- title:
--   Scalar Sigma Basis: trace sig
-- statement:
--   The Scalar Sigma Basis construction uses the trace sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigBasisApply.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigBasisApply.lean#L48-L53

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigBasisApply
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarSigmaBasis
open GlobalTheory.UnitLemma
variable {K : UQ} (B : InvAlg K)

theorem GlobalTheory.ScalarSigmaBasis.trace_sig (y : B.A) : Algebra.trace K.E B.A (B.σ y) = K.c (Algebra.trace K.E B.A y) := by sorry
