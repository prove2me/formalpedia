-- Prove2me | Theorems.hex_4a.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_height_span_prime
-- name    : GroundTheory.Arith.SchemeCoh.height_span_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:44.758838+00:00
-- url     : https://prove2.me/theorems/4ad9026a-389e-4592-989b-f5f1707858ee
-- title:
--   Scheme Coh: height span prime
-- statement:
--   The Scheme Coh construction uses the height span prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L152-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L152-L161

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

theorem GroundTheory.Arith.SchemeCoh.height_span_prime {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {π : R}
    (hπ : Prime π) : (Ideal.span {π}).height = 1 := by sorry
