-- Prove2me | Theorems.hex_53.hex_ec.Thm_GlobalTheory_ExactZero_algebraMapInv_delAt
-- name    : GlobalTheory.ExactZero.algebraMapInv_delAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:10.242689+00:00
-- url     : https://prove2.me/theorems/53ec6a10-b9be-5b32-b86e-b8f7834cc409
-- title:
--   Exact Zero: algebra Map Inv del At
-- statement:
--   The Exact Zero construction uses the algebra Map Inv del At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L23-L25

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CxForm
open GlobalTheory GlobalTheory.ExactZero

theorem GlobalTheory.ExactZero.algebraMapInv_delAt {n : ℕ} (u : ReciprocityTheory.L2DbarEstimates.V n → Alt n) (v : ReciprocityTheory.L2DbarEstimates.V n) :
    ExteriorAlgebra.algebraMapInv (delAt u v) = 0 := by sorry
