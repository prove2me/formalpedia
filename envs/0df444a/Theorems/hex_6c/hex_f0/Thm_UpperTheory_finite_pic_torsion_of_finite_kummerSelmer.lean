-- Prove2me | Theorems.hex_6c.hex_f0.Thm_UpperTheory_finite_pic_torsion_of_finite_kummerSelmer
-- name    : UpperTheory.finite_pic_torsion_of_finite_kummerSelmer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:25.335251+00:00
-- url     : https://prove2.me/theorems/6cf052af-5699-5291-9381-8f3fb10d1c19
-- title:
--   Upper Theory: finite pic torsion of finite kummer Selmer
-- statement:
--   The Upper Theory construction uses the finite pic torsion of finite kummer Selmer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FinitePicTorsionOfFiniteKummerSelmer.lean#L56-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FinitePicTorsionOfFiniteKummerSelmer.lean#L56-L96

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_6e.hex_9a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FinitePicTorsionOfFiniteKummerSelmer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.finite_pic_torsion_of_finite_kummerSelmer :
    LateralTheory.E.LeafPicCut.LeafSelPic → ∀ (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] [IsFunctionField k (FractionRing B)] (q : ℕ) [NeZero q], FinCls q (SelAll k (FractionRing B) q) → Finite {c : CommRing.Pic B // c ^ q = 1} := by sorry
