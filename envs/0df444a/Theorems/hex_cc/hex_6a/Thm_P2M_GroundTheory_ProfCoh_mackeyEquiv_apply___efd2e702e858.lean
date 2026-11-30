-- Prove2me | Theorems.hex_cc.hex_6a.Thm_P2M_GroundTheory_ProfCoh_mackeyEquiv_apply___efd2e702e858
-- name    : P2M_GroundTheory_ProfCoh_mackeyEquiv_apply___efd2e702e858
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:56.910229+00:00
-- url     : https://prove2.me/theorems/cc6ad8fa-1443-5f7b-ba7c-2cf1065b16aa
-- title:
--   P2 M Ground Theory Prof Coh mackey Equiv apply   efd2e702e858: P2 M Ground Theory Prof Coh mackey Equiv apply   efd2e702e858
-- statement:
--   The P2 M Ground Theory Prof Coh mackey Equiv apply   efd2e702e858 construction uses the P2 M Ground Theory Prof Coh mackey Equiv apply   efd2e702e858 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula.lean#L146-L149

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)

theorem P2M_GroundTheory_ProfCoh_mackeyEquiv_apply___efd2e702e858 (f : Rep.coind U.subtype N) (h₀ : H) (d : MackeyDoubleCoset U ι) :
    mackeyEquiv U ι N ((Rep.coind U.subtype N).ρ (ι h₀) f) d =
      (mackeySummand U ι N d.out).ρ h₀ (mackeyEquiv U ι N f d) := by sorry

alias «GroundTheory».«ProfCoh».«mackeyEquiv_apply_ρ» := P2M_GroundTheory_ProfCoh_mackeyEquiv_apply___efd2e702e858
