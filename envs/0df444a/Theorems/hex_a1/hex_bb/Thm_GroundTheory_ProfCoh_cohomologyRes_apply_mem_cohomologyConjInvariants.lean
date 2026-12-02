-- Prove2me | Theorems.hex_a1.hex_bb.Thm_GroundTheory_ProfCoh_cohomologyRes_apply_mem_cohomologyConjInvariants
-- name    : GroundTheory.ProfCoh.cohomologyRes_apply_mem_cohomologyConjInvariants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:08.115809+00:00
-- url     : https://prove2.me/theorems/a1bbebd4-f18c-50f2-aeee-c2e9dc951f06
-- title:
--   Prof Coh: cohomology Res apply mem cohomology Conj Invariants
-- statement:
--   The Prof Coh construction uses the cohomology Res apply mem cohomology Conj Invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L120-L122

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
variable [CompactSpace G]

theorem GroundTheory.ProfCoh.cohomologyRes_apply_mem_cohomologyConjInvariants (n : ℕ) (x : cohomology A n) :
    (cohomologyRes A N n).hom x ∈ cohomologyConjInvariants A N n := by sorry
