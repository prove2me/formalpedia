-- Prove2me | Theorems.hex_d9.hex_dd.Thm_P2M_GlobalTheory_AV_AbVar_multilinear_quadratic_isHomogeneous__e1fe34fa9ccf
-- name    : P2M_GlobalTheory_AV_AbVar_multilinear_quadratic_isHomogeneous__e1fe34fa9ccf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:21.775651+00:00
-- url     : https://prove2.me/theorems/d9dd5f8f-2974-5667-a061-6d6b50f06325
-- title:
--   P2 M Global Theory AV Ab Var multilinear quadratic is Homogeneous  e1fe34fa9ccf: P2 M Global Theory AV Ab Var multilinear quadratic is Homogeneous  e1fe34fa9ccf
-- statement:
--   The P2 M Global Theory AV Ab Var multilinear quadratic is Homogeneous  e1fe34fa9ccf construction uses the P2 M Global Theory AV Ab Var multilinear quadratic is Homogeneous  e1fe34fa9ccf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomDegreeIntegerCombinationIsHomogeneous.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomDegreeIntegerCombinationIsHomogeneous.lean#L15-L38

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuadraticIsHomogeneous
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymmStatement
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyTopSelfIntersectionAmplePosStatement
import Definitions.hex_6a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackEqDegreeMulIntersectionStatement
import Definitions.hex_73.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPullbackSymmetricClassIntegralCombinationStatement
import Definitions.hex_ab.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDegreeIntegerCombinationIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory

theorem P2M_GlobalTheory_AV_AbVar_multilinear_quadratic_isHomogeneous__e1fe34fa9ccf (P : Type*) [AddCommGroup P] (g n : ℕ)
    (M : MultilinearMap ℤ (fun _ : Fin g => P) ℤ) (a : Fin n → Fin n → P) :
    ∃ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous (2 * g) ∧
      ∀ m : Fin n → ℤ, MvPolynomial.eval m F = M (fun _ => ∑ i, ∑ j, (m i * m j) • a i j) := by sorry

alias «GlobalTheory».«AV».«AbVar».«multilinear_quadratic_isHomogeneous'» := P2M_GlobalTheory_AV_AbVar_multilinear_quadratic_isHomogeneous__e1fe34fa9ccf
