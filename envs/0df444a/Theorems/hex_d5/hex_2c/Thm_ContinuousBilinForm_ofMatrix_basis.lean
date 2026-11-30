-- Prove2me | Theorems.hex_d5.hex_2c.Thm_ContinuousBilinForm_ofMatrix_basis
-- name    : ContinuousBilinForm.ofMatrix_basis
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:16.896022+00:00
-- url     : https://prove2.me/theorems/d52ce630-4076-4cd1-bfa6-fe80b9e248e2
-- title:
--   Continuous Bilin Form: of Matrix basis
-- statement:
--   The source theorem `ContinuousBilinForm.ofMatrix_basis` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L156-L157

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

theorem ContinuousBilinForm.ofMatrix_basis (i j : n) : ofMatrix M b (b i) (b j) = M i j := by sorry
