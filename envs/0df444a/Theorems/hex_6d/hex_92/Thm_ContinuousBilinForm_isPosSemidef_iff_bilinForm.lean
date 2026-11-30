-- Prove2me | Theorems.hex_6d.hex_92.Thm_ContinuousBilinForm_isPosSemidef_iff_bilinForm
-- name    : ContinuousBilinForm.isPosSemidef_iff_bilinForm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:18.433325+00:00
-- url     : https://prove2.me/theorems/6d92ebe2-f395-46e6-b5af-c268832d53df
-- title:
--   Continuous Bilin Form: is Pos Semidef iff bilin Form
-- statement:
--   The source theorem `ContinuousBilinForm.isPosSemidef_iff_bilinForm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L233-L237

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

theorem ContinuousBilinForm.isPosSemidef_iff_bilinForm :
    f.IsPosSemidef ↔ (f.toBilinForm).IsPosSemidef := by sorry
