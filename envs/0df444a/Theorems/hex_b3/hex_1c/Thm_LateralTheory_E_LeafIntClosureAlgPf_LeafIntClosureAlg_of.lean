-- Prove2me | Theorems.hex_b3.hex_1c.Thm_LateralTheory_E_LeafIntClosureAlgPf_LeafIntClosureAlg_of
-- name    : LateralTheory.E.LeafIntClosureAlgPf.LeafIntClosureAlg_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:06.234069+00:00
-- url     : https://prove2.me/theorems/b31c17e5-68da-5820-a281-317ba780c855
-- title:
--   Leaf Int Closure Alg Pf: Leaf Int Closure Alg of
-- statement:
--   The Leaf Int Closure Alg Pf construction uses the Leaf Int Closure Alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L86-L91

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]

theorem LateralTheory.E.LeafIntClosureAlgPf.LeafIntClosureAlg_of (h : LeafIntClFinite) : LeafIntClosureAlg := by sorry
