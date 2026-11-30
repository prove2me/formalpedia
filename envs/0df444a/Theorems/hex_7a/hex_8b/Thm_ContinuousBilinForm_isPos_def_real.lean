-- Prove2me | Theorems.hex_7a.hex_8b.Thm_ContinuousBilinForm_isPos_def_real
-- name    : ContinuousBilinForm.isPos_def_real
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:20.910718+00:00
-- url     : https://prove2.me/theorems/7a8b9301-497e-58ef-8c17-fd4132c0354c
-- title:
--   Continuous Bilin Form: is Pos def real
-- statement:
--   The source theorem `ContinuousBilinForm.isPos_def_real` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L191-L191

import Definitions.hex_ae.hex_8e.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F004


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix

section ofMatrix

variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

end ofMatrix

end Matrix





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

theorem ContinuousBilinForm.isPos_def_real : f.IsPos ↔ ∀ x, 0 ≤ f x x := by sorry
