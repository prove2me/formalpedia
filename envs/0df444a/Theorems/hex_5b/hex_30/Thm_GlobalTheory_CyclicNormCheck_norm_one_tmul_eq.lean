-- Prove2me | Theorems.hex_5b.hex_30.Thm_GlobalTheory_CyclicNormCheck_norm_one_tmul_eq
-- name    : GlobalTheory.CyclicNormCheck.norm_one_tmul_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:49:54.650833+00:00
-- url     : https://prove2.me/theorems/5b303f79-b955-4b77-8b17-f51c452a8d44
-- title:
--   Cyclic Norm Check: norm one tmul eq
-- statement:
--   The Cyclic Norm Check construction uses the norm one tmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/LocalConditionsOfGlobal.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/LocalConditionsOfGlobal.lean#L8-L18

import Mathlib
import Definitions.hex_10.hex_c9.Def_Formalism_UnipotentAdelicQuotients_CyclicNormPrinciple
import Definitions.hex_cc.hex_dc.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_LocalConditionsOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open GlobalTheory GlobalTheory.CyclicNormCheck

theorem GlobalTheory.CyclicNormCheck.norm_one_tmul_eq {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Module.Finite F E] (y : E) :
    Algebra.norm K ((1 : K) ⊗ₜ[F] y) = algebraMap F K (Algebra.norm F y) := by sorry
