-- Prove2me | Theorems.hex_76.hex_fc.Thm_ContinuousBilinForm_ofMatrix_apply
-- name    : ContinuousBilinForm.ofMatrix_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:03.366062+00:00
-- url     : https://prove2.me/theorems/76fc5873-9f66-5a01-8ff8-216499f6810f
-- title:
--   Continuous Bilin Form: of Matrix apply
-- statement:
--   The source theorem `ContinuousBilinForm.ofMatrix_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L151-L154

import Definitions.hex_4e.hex_1b.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F003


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



variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix



variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

open scoped Matrix in
theorem ContinuousBilinForm.ofMatrix_apply (x y : E) :
    ofMatrix M b x y = b.repr x ⬝ᵥ M *ᵥ b.repr y := by sorry
