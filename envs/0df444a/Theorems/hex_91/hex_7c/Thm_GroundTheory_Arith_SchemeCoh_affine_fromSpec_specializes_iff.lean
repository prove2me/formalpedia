-- Prove2me | Theorems.hex_91.hex_7c.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_specializes_iff
-- name    : GroundTheory.Arith.SchemeCoh.affine_fromSpec_specializes_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:08.014329+00:00
-- url     : https://prove2.me/theorems/917c8923-7ac6-57c3-975d-0b0e16bf0536
-- title:
--   Scheme Coh: affine from Spec specializes iff
-- statement:
--   The Scheme Coh construction uses the affine from Spec specializes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L175-L178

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

theorem GroundTheory.Arith.SchemeCoh.affine_fromSpec_specializes_iff (q q' : Spec Γ(X, U)) :
    hU.fromSpec q ⤳ hU.fromSpec q' ↔ q.asIdeal ≤ q'.asIdeal := by sorry
