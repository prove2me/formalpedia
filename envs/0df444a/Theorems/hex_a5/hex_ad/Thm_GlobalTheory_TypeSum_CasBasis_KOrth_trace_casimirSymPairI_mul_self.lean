-- Prove2me | Theorems.hex_a5.hex_ad.Thm_GlobalTheory_TypeSum_CasBasis_KOrth_trace_casimirSymPairI_mul_self
-- name    : GlobalTheory.TypeSum.CasBasis.KOrth.trace_casimirSymPairI_mul_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:45.697139+00:00
-- url     : https://prove2.me/theorems/a5ad41d9-7422-57ba-8f03-764ab3b14729
-- title:
--   KOrth: trace casimir Sym Pair I mul self
-- statement:
--   The KOrth construction uses the trace casimir Sym Pair I mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L44-L49

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasis.KOrth.trace_casimirSymPairI_mul_self {a b : Fin n} (h : a < b) :
    trace (((invSqrtTwo * Complex.I) • (unitE a b + unitE b a)) * ((invSqrtTwo * Complex.I) • (unitE a b + unitE b a))) = -1 := by sorry
