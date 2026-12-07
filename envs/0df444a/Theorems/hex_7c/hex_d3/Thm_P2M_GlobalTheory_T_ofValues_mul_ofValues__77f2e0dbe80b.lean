-- Prove2me | Theorems.hex_7c.hex_d3.Thm_P2M_GlobalTheory_T_ofValues_mul_ofValues__77f2e0dbe80b
-- name    : P2M_GlobalTheory_T_ofValues_mul_ofValues__77f2e0dbe80b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:50.68974+00:00
-- url     : https://prove2.me/theorems/7cd327dd-1353-51d3-9010-101de7804e30
-- title:
--   P2 M Global Theory T of Values mul of Values  77f2e0dbe80b: P2 M Global Theory T of Values mul of Values  77f2e0dbe80b
-- statement:
--   The P2 M Global Theory T of Values mul of Values  77f2e0dbe80b construction uses the P2 M Global Theory T of Values mul of Values  77f2e0dbe80b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValuesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValuesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_ofValues_mul_ofValues__77f2e0dbe80b : ∀ {n : ℕ} (α β : V n → V n → ℂ), ofValues α * ofValues β = ofValuesTwo (wedge α β) := by sorry

alias «GlobalTheory».«T».«ofValues_mul_ofValues'» := P2M_GlobalTheory_T_ofValues_mul_ofValues__77f2e0dbe80b
