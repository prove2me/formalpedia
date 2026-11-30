-- Prove2me | Theorems.hex_8c.hex_e9.Thm_ContinuousBilinForm_dotProduct_toMatrix_mulVec
-- name    : ContinuousBilinForm.dotProduct_toMatrix_mulVec
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:01:11.023843+00:00
-- url     : https://prove2.me/theorems/8ce952e3-82ad-42ff-a220-77c038bcfce7
-- title:
--   Continuous Bilin Form: dot Product to Matrix mul Vec
-- statement:
--   The source theorem `ContinuousBilinForm.dotProduct_toMatrix_mulVec` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L119-L126

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002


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

theorem ContinuousBilinForm.dotProduct_toMatrix_mulVec (x y : n → 𝕜) :
    x ⬝ᵥ (f.toMatrix b) *ᵥ y = f (b.equivFun.symm x) (b.equivFun.symm y) := by sorry
