-- Prove2me | Theorems.hex_93.hex_6a.Thm_GlobalTheory_Nef_adjoin_simple_inv_eq
-- name    : GlobalTheory.Nef.adjoin_simple_inv_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:55:52.123223+00:00
-- url     : https://prove2.me/theorems/936a2644-11bf-59f9-bbfc-6de79e229d2e
-- title:
--   Nef: adjoin simple inv eq
-- statement:
--   The Nef construction uses the adjoin simple inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionFieldFiniteSupportSumOrderEqZero.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionFieldFiniteSupportSumOrderEqZero.lean#L16-L23

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.Nef

theorem GlobalTheory.Nef.adjoin_simple_inv_eq (k F : Type) [Field k] [Field F] [Algebra k F] (x : F) :
    k⟮x⁻¹⟯ = k⟮x⟯ := by sorry
