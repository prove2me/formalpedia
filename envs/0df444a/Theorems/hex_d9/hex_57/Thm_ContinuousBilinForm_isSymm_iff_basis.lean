-- Prove2me | Theorems.hex_d9.hex_57.Thm_ContinuousBilinForm_isSymm_iff_basis
-- name    : ContinuousBilinForm.isSymm_iff_basis
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:09:11.604971+00:00
-- url     : https://prove2.me/theorems/d9575a13-f950-554a-8fdb-5247ad1c8229
-- title:
--   Continuous Bilin Form: is Symm iff basis
-- statement:
--   The source theorem `ContinuousBilinForm.isSymm_iff_basis` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L85-L101

import Definitions.hex_44.hex_23.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F001


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)



variable {f}

variable (f)

theorem ContinuousBilinForm.isSymm_iff_basis : f.IsSymm ↔ ∀ i j, f (b i) (b j) = f (b j) (b i) := by sorry
