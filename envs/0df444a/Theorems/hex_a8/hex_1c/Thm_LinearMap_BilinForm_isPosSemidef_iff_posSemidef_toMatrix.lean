-- Prove2me | Theorems.hex_a8.hex_1c.Thm_LinearMap_BilinForm_isPosSemidef_iff_posSemidef_toMatrix
-- name    : LinearMap.BilinForm.isPosSemidef_iff_posSemidef_toMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:28:33.024056+00:00
-- url     : https://prove2.me/theorems/a81c30af-1bc5-5520-b1ef-a1125e2d6282
-- title:
--   Linear Map Bilin Form: is Pos Semidef iff pos Semidef to Matrix
-- statement:
--   The source theorem `LinearMap.BilinForm.isPosSemidef_iff_posSemidef_toMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L241-L245

import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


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

variable {f} [Fintype n] [DecidableEq n]

theorem LinearMap.BilinForm.isPosSemidef_iff_posSemidef_toMatrix (f : LinearMap.BilinForm ℝ E)
    (b : Basis n ℝ E) :
    f.IsPosSemidef ↔ (LinearMap.BilinForm.toMatrix b f).PosSemidef := by sorry
