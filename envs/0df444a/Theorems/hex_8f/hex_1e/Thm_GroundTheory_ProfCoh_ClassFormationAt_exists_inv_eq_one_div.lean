-- Prove2me | Theorems.hex_8f.hex_1e.Thm_GroundTheory_ProfCoh_ClassFormationAt_exists_inv_eq_one_div
-- name    : GroundTheory.ProfCoh.ClassFormationAt.exists_inv_eq_one_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:50:25.596165+00:00
-- url     : https://prove2.me/theorems/8f1e3cf0-9ab3-5b72-b4ee-79f1b9370fce
-- title:
--   Class Formation At: exists inv eq one div
-- statement:
--   The Class Formation At construction uses the exists inv eq one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations.lean#L97-L101

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.ClassFormationAt
variable [CompactSpace G] [TotallyDisconnectedSpace G] {P : Set Nat.Primes}
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormationAt P C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
omit [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.ClassFormationAt.exists_inv_eq_one_div (W : OpenSubgroup G) {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ P) :
    ∃ x : H2Open C W, F.inv W x = QZ.mk (1 / (n : ℚ)) := by sorry
