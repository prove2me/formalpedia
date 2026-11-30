-- Prove2me | Theorems.hex_66.hex_6d.Thm_ContinuousBilinForm_ext_iff_of_isSymm
-- name    : ContinuousBilinForm.ext_iff_of_isSymm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:01:18.268727+00:00
-- url     : https://prove2.me/theorems/666d27f3-315f-4fd4-8cda-1864e342dd35
-- title:
--   Continuous Bilin Form: ext iff of is Symm
-- statement:
--   A symmetric continuous bilinear form is characterized by the values it takes on the diagonal.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L77-L81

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

theorem ContinuousBilinForm.ext_iff_of_isSymm {g : ContinuousBilinForm 𝕜 E} (hf : IsSymm f) (hg : IsSymm g) :
    f = g ↔ ∀ x, f x x = g x x := by sorry
