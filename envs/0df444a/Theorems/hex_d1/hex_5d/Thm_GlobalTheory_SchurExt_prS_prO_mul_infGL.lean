-- Prove2me | Theorems.hex_d1.hex_5d.Thm_GlobalTheory_SchurExt_prS_prO_mul_infGL
-- name    : GlobalTheory.SchurExt.prS_prO_mul_infGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:31:44.620464+00:00
-- url     : https://prove2.me/theorems/d15d6e2f-e046-5e8e-ae56-c12abf63ad86
-- title:
--   Schur Ext: pr S pr O mul inf GL
-- statement:
--   The Schur Ext construction uses the pr S pr O mul inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsMulInfiniteAdelicGL.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsMulInfiniteAdelicGL.lean#L37-L43

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_47.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.prS_prO_mul_infGL : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (g : GA E a) (y : GL (Fin a) (Cinf E)),
    prS S a (g * infGL E a y) = prS S a g * infGL E a y ∧ prO S a (g * infGL E a y) = prO S a g := by sorry
