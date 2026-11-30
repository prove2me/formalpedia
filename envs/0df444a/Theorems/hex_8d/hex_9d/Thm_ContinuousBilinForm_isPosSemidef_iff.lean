-- Prove2me | Theorems.hex_8d.hex_9d.Thm_ContinuousBilinForm_isPosSemidef_iff
-- name    : ContinuousBilinForm.isPosSemidef_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:17.527184+00:00
-- url     : https://prove2.me/theorems/8d9d1266-bb8e-54ee-bc6c-9179cc896d4e
-- title:
--   Continuous Bilin Form: is Pos Semidef iff
-- statement:
--   The source theorem `ContinuousBilinForm.isPosSemidef_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L229-L231

import Definitions.hex_84.hex_12.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F005


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]

section RCLike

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

section IsPos

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

variable [Fintype n] [DecidableEq n]

end Real

end IsPos

end RCLike





variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)



variable {f}

variable (f)

theorem ContinuousBilinForm.isPosSemidef_iff : f.IsPosSemidef ↔ f.IsSymm ∧ f.IsPos := by sorry
