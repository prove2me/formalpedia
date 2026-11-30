-- Prove2me | Theorems.hex_c6.hex_ce.Thm_GroundTheory_ProfCoh_ClassFormationAt_inv_cohomologyCoresLE
-- name    : GroundTheory.ProfCoh.ClassFormationAt.inv_cohomologyCoresLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:04.195784+00:00
-- url     : https://prove2.me/theorems/c6ce6234-1c04-50d9-acda-5816c1ce04d7
-- title:
--   Class Formation At: inv cohomology Cores LE
-- statement:
--   The Class Formation At construction uses the inv cohomology Cores LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L103-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L103-L117

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.ClassFormationAt
variable [CompactSpace G] {P : Set Nat.Primes} {C : Rep.{u} k G} [IsDiscreteRep C]
  (F : ClassFormationAt P C) {U V : OpenSubgroup G} (hVU : V ≤ U)

theorem GroundTheory.ProfCoh.ClassFormationAt.inv_cohomologyCoresLE
    (hP : ∀ p : Nat.Primes, (p : ℕ) ∣ (V : Subgroup G).relIndex U → p ∈ P) (x : H2Open C V)
    {n : ℕ} (hn : n ≠ 0) (hnP : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ P) (hx : n • F.inv V x = 0) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by sorry
