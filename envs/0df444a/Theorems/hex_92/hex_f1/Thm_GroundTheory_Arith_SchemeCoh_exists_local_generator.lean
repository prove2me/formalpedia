-- Prove2me | Theorems.hex_92.hex_f1.Thm_GroundTheory_Arith_SchemeCoh_exists_local_generator
-- name    : GroundTheory.Arith.SchemeCoh.exists_local_generator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:50.848869+00:00
-- url     : https://prove2.me/theorems/92f155c3-8a8e-4618-8389-b2cfa99231b2
-- title:
--   Scheme Coh: exists local generator
-- statement:
--   The Scheme Coh construction uses the exists local generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L77-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L77-L124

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
variable {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]

theorem GroundTheory.Arith.SchemeCoh.exists_local_generator (S : Type*) [CommRing S] [IsDomain S] [Algebra A S]
    [IsLocalization.AtPrime S p] [UniqueFactorizationMonoid S]
    {q : Ideal A} [q.IsPrime] (hqp : q ≤ p) (hq : q.height = 1) :
    ∃ a ∈ q, (∀ b ∈ q, ∃ c : A, ∃ t : A, t ∉ p ∧ b * t = a * c) ∧
      ∀ q' : Ideal A, q'.IsPrime → q' ≤ p → q'.height = 1 → a ∈ q' → q' = q := by sorry
