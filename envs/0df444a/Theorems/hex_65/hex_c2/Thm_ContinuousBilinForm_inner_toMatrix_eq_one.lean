-- Prove2me | Theorems.hex_65.hex_c2.Thm_ContinuousBilinForm_inner_toMatrix_eq_one
-- name    : ContinuousBilinForm.inner_toMatrix_eq_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:15.110286+00:00
-- url     : https://prove2.me/theorems/65c24e9d-f221-4e6d-ae9f-d93f4b5a6c3f
-- title:
--   Continuous Bilin Form: inner to Matrix eq one
-- statement:
--   The source theorem `ContinuousBilinForm.inner_toMatrix_eq_one` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L294-L296

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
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

variable [Fintype n] [DecidableEq n] (b : OrthonormalBasis n ℝ E)

theorem ContinuousBilinForm.inner_toMatrix_eq_one : (ContinuousBilinForm.inner E).toMatrix b.toBasis = 1 := by sorry
