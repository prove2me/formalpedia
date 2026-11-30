-- Prove2me | Theorems.hex_4b.hex_e4.Thm_LateralTheory_E_LeafIntClosureAlgPf_isFractionRing_intClosure
-- name    : LateralTheory.E.LeafIntClosureAlgPf.isFractionRing_intClosure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:39.436521+00:00
-- url     : https://prove2.me/theorems/4be44f89-304d-4192-95be-5090b5ea63ff
-- title:
--   Leaf Int Closure Alg Pf: is Fraction Ring int Closure
-- statement:
--   The Leaf Int Closure Alg Pf construction uses the is Fraction Ring int Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L44-L55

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
variable (Ω)

theorem LateralTheory.E.LeafIntClosureAlgPf.isFractionRing_intClosure (u : L) [FiniteDimensional (IntermediateField.adjoin Ω {u}) L] :
    IsFractionRing (integralClosure (Algebra.adjoin Ω {u}) L) L := by sorry
