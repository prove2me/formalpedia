-- Prove2me | Theorems.hex_d8.hex_46.Thm_GroundTheory_ProfCoh_d_iCycles_hom_apply
-- name    : GroundTheory.ProfCoh.d_iCycles_hom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:44:48.336491+00:00
-- url     : https://prove2.me/theorems/d8461f0f-87f7-5f55-9214-00928f4ab339
-- title:
--   Prof Coh: d i Cycles hom apply
-- statement:
--   The Prof Coh construction uses the d i Cycles hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L264-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L264-L266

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
variable {k : Type u} [CommRing k]

theorem GroundTheory.ProfCoh.d_iCycles_hom_apply (P : CochainComplex (ModuleCat.{u} k) ℕ) (n j : ℕ) (z : P.cycles n) :
    (P.d n j).hom ((P.iCycles n).hom z) = 0 := by sorry
