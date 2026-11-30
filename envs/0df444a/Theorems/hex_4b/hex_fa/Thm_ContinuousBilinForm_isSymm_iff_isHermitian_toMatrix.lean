-- Prove2me | Theorems.hex_4b.hex_fa.Thm_ContinuousBilinForm_isSymm_iff_isHermitian_toMatrix
-- name    : ContinuousBilinForm.isSymm_iff_isHermitian_toMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:09:15.221213+00:00
-- url     : https://prove2.me/theorems/4bfa6d55-f4ac-426e-a772-082fde903d8d
-- title:
--   Continuous Bilin Form: is Symm iff is Hermitian to Matrix
-- statement:
--   The source theorem `ContinuousBilinForm.isSymm_iff_isHermitian_toMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L198-L200

import Definitions.hex_44.hex_23.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F001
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

variable [Fintype n] [DecidableEq n]

theorem ContinuousBilinForm.isSymm_iff_isHermitian_toMatrix : f.IsSymm ↔ (f.toMatrix b).IsHermitian := by sorry
