-- Prove2me | Theorems.hex_73.hex_30.Thm_GroundTheory_ProfCoh_mem_cohomologyConjInvariants_iff
-- name    : GroundTheory.ProfCoh.mem_cohomologyConjInvariants_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:08.00974+00:00
-- url     : https://prove2.me/theorems/7330f02c-b660-584a-929f-be5e1f9a2469
-- title:
--   Prof Coh: mem cohomology Conj Invariants iff
-- statement:
--   The Prof Coh construction uses the mem cohomology Conj Invariants iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L98-L104

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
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
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace N]

theorem GroundTheory.ProfCoh.mem_cohomologyConjInvariants_iff (n : ℕ) (x : cohomology (Rep.res N.subtype A) n) :
    x ∈ cohomologyConjInvariants A N n ↔ x ∈ (cohomologyConjRep A N n).invariants := by sorry
