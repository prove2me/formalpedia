-- Prove2me | Theorems.hex_af.hex_09.Thm_ContinuousBilinForm_toBilinForm_apply
-- name    : ContinuousBilinForm.toBilinForm_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:06.8166+00:00
-- url     : https://prove2.me/theorems/af09f889-92a0-58a0-81a1-7263f8b8c31b
-- title:
--   Continuous Bilin Form: to Bilin Form apply
-- statement:
--   The source theorem `ContinuousBilinForm.toBilinForm_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L38-L39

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

@[simp]
theorem ContinuousBilinForm.toBilinForm_apply (x y : E) : f.toBilinForm x y = f x y := by sorry
