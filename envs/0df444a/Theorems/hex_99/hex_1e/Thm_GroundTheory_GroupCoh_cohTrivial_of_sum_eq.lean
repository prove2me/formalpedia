-- Prove2me | Theorems.hex_99.hex_1e.Thm_GroundTheory_GroupCoh_cohTrivial_of_sum_eq
-- name    : GroundTheory.GroupCoh.cohTrivial_of_sum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:19:03.9613+00:00
-- url     : https://prove2.me/theorems/991ecf0a-3688-4376-a429-7bafdb66e0df
-- title:
--   Group Coh: coh Trivial of sum eq
-- statement:
--   The Group Coh construction uses the coh Trivial of sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivialBasic.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivialBasic.lean#L64-L67

import Mathlib
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_40.hex_2f.Def_GroundTheory_TateCohomology_CoindOne
import Definitions.hex_39.hex_78.Def_GroundTheory_TateCohomology_UniquelyDivisible
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem GroundTheory.GroupCoh.cohTrivial_of_sum_eq [Fintype G] (M : Rep.{u} k G) (φ : M.V →ₗ[k] M.V)
    (hφ : ∀ m : M, ∑ g : G, M.ρ g (φ (M.ρ g⁻¹ m)) = m) : CohTrivial M := by sorry
