-- Prove2me | Theorems.hex_6e.hex_f2.Thm_ContinuousBilinForm_inner_apply_u0027__u0027__p2m_9a1cb3c2cc13
-- name    : ContinuousBilinForm.inner_apply_u0027__u0027__p2m_9a1cb3c2cc13
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:18.029259+00:00
-- url     : https://prove2.me/theorems/6ef226fe-99f3-4de9-acd6-437610850fb2
-- title:
--   Continuous Bilin Form: inner apply
-- statement:
--   The source theorem `ContinuousBilinForm.inner_apply''` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L286-L286

import Definitions.hex_91.hex_d9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F006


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



section NormedSpace

variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)

section IsPosSemidef

variable {f}

variable (f)

variable {f} [Fintype n] [DecidableEq n]

end IsPosSemidef

end NormedSpace



variable [InnerProductSpace ℝ E]

open scoped InnerProductSpace

theorem ContinuousBilinForm.inner_apply_u0027__u0027__p2m_9a1cb3c2cc13 (x : E) : ContinuousBilinForm.inner E x = inner ℝ x := by sorry
