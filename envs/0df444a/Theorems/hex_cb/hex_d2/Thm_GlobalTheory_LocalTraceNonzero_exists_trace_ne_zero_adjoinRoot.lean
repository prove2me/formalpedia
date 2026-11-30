-- Prove2me | Theorems.hex_cb.hex_d2.Thm_GlobalTheory_LocalTraceNonzero_exists_trace_ne_zero_adjoinRoot
-- name    : GlobalTheory.LocalTraceNonzero.exists_trace_ne_zero_adjoinRoot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:43:53.864704+00:00
-- url     : https://prove2.me/theorems/cbd2eaaa-4e0e-59b6-9f39-ab63ade19a60
-- title:
--   Local Trace Nonzero: exists trace ne zero adjoin Root
-- statement:
--   The Local Trace Nonzero construction uses the exists trace ne zero adjoin Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L23-L29

import Mathlib
import Definitions.hex_2c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMapStatement
import Definitions.hex_1a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpolyStatement
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotentStatement
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.LocalTraceNonzero

theorem GlobalTheory.LocalTraceNonzero.exists_trace_ne_zero_adjoinRoot (l : ℕ) [Fact l.Prime] (p : (ZMod l)[X]) (hp : Irreducible p) :
    ∃ z : AdjoinRoot p, Algebra.trace (ZMod l) (AdjoinRoot p) z ≠ 0 := by sorry
