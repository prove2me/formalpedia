-- Prove2me | Theorems.hex_c8.hex_6c.Thm_GroundTheory_Arith_SchemeCoh_mem_range_of_forall_prime
-- name    : GroundTheory.Arith.SchemeCoh.mem_range_of_forall_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:52.642582+00:00
-- url     : https://prove2.me/theorems/c86c8eb0-cc89-4d3e-8491-3143df5566d2
-- title:
--   Scheme Coh: mem range of forall prime
-- statement:
--   The Scheme Coh construction uses the mem range of forall prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L130-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L130-L150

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

theorem GroundTheory.Arith.SchemeCoh.mem_range_of_forall_prime (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (f : K) (h : ∀ π : R, Prime π → ∃ b t : R, ¬ π ∣ t ∧ f * algebraMap R K t = algebraMap R K b) :
    f ∈ (algebraMap R K).range := by sorry
