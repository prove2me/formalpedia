-- Prove2me | Theorems.hex_7a.hex_3f.Thm_GlobalTheory_LocalTraceNonzero_henselian_of_finite
-- name    : GlobalTheory.LocalTraceNonzero.henselian_of_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:43:58.116634+00:00
-- url     : https://prove2.me/theorems/7a3f5d1c-a265-481d-9301-dfdf73ce640b
-- title:
--   Local Trace Nonzero: henselian of finite
-- statement:
--   The Local Trace Nonzero construction uses the henselian of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L18-L21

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

theorem GlobalTheory.LocalTraceNonzero.henselian_of_finite (A : Type) [CommRing A] [Finite A] [IsLocalRing A] :
    HenselianLocalRing A := by sorry
