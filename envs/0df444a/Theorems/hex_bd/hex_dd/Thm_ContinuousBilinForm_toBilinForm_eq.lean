-- Prove2me | Theorems.hex_bd.hex_dd.Thm_ContinuousBilinForm_toBilinForm_eq
-- name    : ContinuousBilinForm.toBilinForm_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:09.982952+00:00
-- url     : https://prove2.me/theorems/bdddd31f-f749-570f-b5f6-de48a4163d8a
-- title:
--   Continuous Bilin Form: to Bilin Form eq
-- statement:
--   The source theorem `ContinuousBilinForm.toBilinForm_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L36-L36

import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

theorem ContinuousBilinForm.toBilinForm_eq : f.toBilinForm = ContinuousLinearMap.toBilinForm f := by sorry
