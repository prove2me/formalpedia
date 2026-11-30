-- Prove2me | Theorems.hex_51.hex_ad.Thm_ContinuousBilinForm_isPosSemidef_inner
-- name    : ContinuousBilinForm.isPosSemidef_inner
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:12.923371+00:00
-- url     : https://prove2.me/theorems/51ad6e63-6c9d-5549-a8d9-61287a1a2c78
-- title:
--   Continuous Bilin Form: is Pos Semidef inner
-- statement:
--   The source theorem `ContinuousBilinForm.isPosSemidef_inner` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L288-L290

import Definitions.hex_84.hex_12.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F005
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

theorem ContinuousBilinForm.isPosSemidef_inner : IsPosSemidef (ContinuousBilinForm.inner E) := by sorry
