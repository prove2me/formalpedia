-- Prove2me | Theorems.hex_4b.hex_e8.Thm_GroundTheory_Arith_SchemeCoh_affine_height_eq_one
-- name    : GroundTheory.Arith.SchemeCoh.affine_height_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:20.981314+00:00
-- url     : https://prove2.me/theorems/4be860cc-44ee-40bb-8fc9-4dac3bdf8902
-- title:
--   Scheme Coh: affine height eq one
-- statement:
--   The Scheme Coh construction uses the affine height eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L183-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L183-L194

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

theorem GroundTheory.Arith.SchemeCoh.affine_height_eq_one (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) : q.asIdeal.height = 1 := by sorry
