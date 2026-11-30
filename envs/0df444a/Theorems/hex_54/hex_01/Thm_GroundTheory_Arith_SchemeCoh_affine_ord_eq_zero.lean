-- Prove2me | Theorems.hex_54.hex_01.Thm_GroundTheory_Arith_SchemeCoh_affine_ord_eq_zero
-- name    : GroundTheory.Arith.SchemeCoh.affine_ord_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:02.015147+00:00
-- url     : https://prove2.me/theorems/54015910-baa3-41a9-83f5-bdb224a6605f
-- title:
--   Scheme Coh: affine ord eq zero
-- statement:
--   The Scheme Coh construction uses the affine ord eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L228-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L228-L241

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.affine_ord_eq_zero (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) [Nonempty U] {a : Γ(X, U)} (ha : a ∉ q.asIdeal) :
    Z.ord (X.germToFunctionField U a) = 0 := by sorry
