-- Prove2me | Theorems.hex_d9.hex_30.Thm_GroundTheory_PAdicHodge_mem_span_unif_pow_iff
-- name    : GroundTheory.PAdicHodge.mem_span_unif_pow_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:13.356147+00:00
-- url     : https://prove2.me/theorems/d93054a3-ef1c-5e1d-90b7-9968dd21a4f6
-- title:
--   PAdic Hodge: mem span unif pow iff
-- statement:
--   The PAdic Hodge construction uses the mem span unif pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L68-L70

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (normInteger K)]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ

theorem GroundTheory.PAdicHodge.mem_span_unif_pow_iff {x : normInteger K} (n : ℕ) :
    x ∈ span {ϖ ^ n} ↔ ‖(x : K)‖ ≤ ‖(ϖ : K)‖ ^ n := by sorry
