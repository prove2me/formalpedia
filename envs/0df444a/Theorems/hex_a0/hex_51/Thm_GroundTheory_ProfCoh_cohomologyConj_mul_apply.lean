-- Prove2me | Theorems.hex_a0.hex_51.Thm_GroundTheory_ProfCoh_cohomologyConj_mul_apply
-- name    : GroundTheory.ProfCoh.cohomologyConj_mul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:12.245851+00:00
-- url     : https://prove2.me/theorems/a0512e69-4a22-5738-bc31-b8bb115a9380
-- title:
--   Prof Coh: cohomology Conj mul apply
-- statement:
--   The Prof Coh construction uses the cohomology Conj mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean#L29-L33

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

theorem GroundTheory.ProfCoh.cohomologyConj_mul_apply (n : ℕ) (g h : G) (x : cohomology (Rep.res N.subtype A) n) :
    (cohomologyConj A N n (g * h)).hom x =
      (cohomologyConj A N n g).hom ((cohomologyConj A N n h).hom x) := by sorry
