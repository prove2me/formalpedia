-- Prove2me | Theorems.hex_52.hex_62.Thm_GlobalTheory_LocalTraceNonzero_isUnit_of_cast_ne_zero
-- name    : GlobalTheory.LocalTraceNonzero.isUnit_of_cast_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:44:01.844556+00:00
-- url     : https://prove2.me/theorems/52623712-fe0c-4895-8ec1-8e5a753ba12c
-- title:
--   Local Trace Nonzero: is Unit of cast ne zero
-- statement:
--   The Local Trace Nonzero construction uses the is Unit of cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePow.lean#L9-L16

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

theorem GlobalTheory.LocalTraceNonzero.isUnit_of_cast_ne_zero (l b : ℕ) [Fact l.Prime] (hb : b ≠ 0) (x : ZMod (l ^ b))
    (hx : ZMod.castHom (dvd_pow_self l hb) (ZMod l) x ≠ 0) : IsUnit x := by sorry
