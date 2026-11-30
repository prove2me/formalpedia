-- Prove2me | Theorems.hex_99.hex_6a.Thm_LateralTheory_E_LeafIntClosureAlgPf_isAlgebraic_adjoin
-- name    : LateralTheory.E.LeafIntClosureAlgPf.isAlgebraic_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:00.495794+00:00
-- url     : https://prove2.me/theorems/996a9001-e9d8-50d6-8e69-5fde8cf205c5
-- title:
--   Leaf Int Closure Alg Pf: is Algebraic adjoin
-- statement:
--   The Leaf Int Closure Alg Pf construction uses the is Algebraic adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L31-L41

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

theorem LateralTheory.E.LeafIntClosureAlgPf.isAlgebraic_adjoin (u : L) [FiniteDimensional (IntermediateField.adjoin Ω {u}) L] :
    Algebra.IsAlgebraic (Algebra.adjoin Ω {u}) L := by sorry
