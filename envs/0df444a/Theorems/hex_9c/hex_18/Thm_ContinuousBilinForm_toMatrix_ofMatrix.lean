-- Prove2me | Theorems.hex_9c.hex_18.Thm_ContinuousBilinForm_toMatrix_ofMatrix
-- name    : ContinuousBilinForm.toMatrix_ofMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:13:10.380767+00:00
-- url     : https://prove2.me/theorems/9c185077-87f4-5adf-b358-f43d92fe1578
-- title:
--   Continuous Bilin Form: to Matrix of Matrix
-- statement:
--   The source theorem `ContinuousBilinForm.toMatrix_ofMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L164-L166

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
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

theorem ContinuousBilinForm.toMatrix_ofMatrix : ofMatrix (f.toMatrix b) b = f := by sorry
