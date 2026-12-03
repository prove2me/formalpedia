-- Prove2me | Theorems.hex_97.hex_f4.Thm_GroundTheory_ProfCoh_revCochain_one_sub
-- name    : GroundTheory.ProfCoh.revCochain_one_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:51.35937+00:00
-- url     : https://prove2.me/theorems/97f4a7e4-87fe-5cf9-8140-a3487d08d2f9
-- title:
--   Prof Coh: rev Cochain one sub
-- statement:
--   The Prof Coh construction uses the rev Cochain one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L202-L212

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

theorem GroundTheory.ProfCoh.revCochain_one_sub (f : (Fin 1 → G) → A) :
    revCochain 1 f - f = (inhomogeneousCochains.d A 0).hom (revHtpyOne A f) +
      revHtpyTwo A ((inhomogeneousCochains.d A 1).hom f) := by sorry
