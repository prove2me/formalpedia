-- Prove2me | Theorems.hex_c8.hex_0a.Thm_LateralTheory_E_LeafIntClosureAlgPf_finiteType_intCl
-- name    : LateralTheory.E.LeafIntClosureAlgPf.finiteType_intCl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:07.48407+00:00
-- url     : https://prove2.me/theorems/c80aa6bd-5f81-589c-9130-616c4e751afc
-- title:
--   Leaf Int Closure Alg Pf: finite Type int Cl
-- statement:
--   The Leaf Int Closure Alg Pf construction uses the finite Type int Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L77-L84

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

theorem LateralTheory.E.LeafIntClosureAlgPf.finiteType_intCl (u : L) (h : Module.Finite (Algebra.adjoin Ω {u}) (integralClosure (Algebra.adjoin Ω {u}) L)) :
    Algebra.FiniteType Ω (intCl Ω u) := by sorry
