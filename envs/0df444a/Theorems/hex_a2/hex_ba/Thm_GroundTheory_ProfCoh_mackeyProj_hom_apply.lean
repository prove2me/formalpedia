-- Prove2me | Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
-- name    : GroundTheory.ProfCoh.mackeyProj_hom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:54:41.782156+00:00
-- url     : https://prove2.me/theorems/a2bac0b3-eb49-5ef9-b3d0-28f6f703f003
-- title:
--   Prof Coh: mackey Proj hom apply
-- statement:
--   The Prof Coh construction uses the mackey Proj hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L63-L65

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)

theorem GroundTheory.ProfCoh.mackeyProj_hom_apply (x : G) (f : Rep.coind U.subtype N) (h : H) :
    ((mackeyProj U ι N x).hom f).1 h = f.1 (x * ι h) := by sorry

attribute [defeq] GroundTheory.ProfCoh.mackeyProj_hom_apply
