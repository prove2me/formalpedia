-- Prove2me | Theorems.hex_64.hex_6b.Thm_GroundTheory_ProfCoh_homologyMap_hom_apply_eq_self
-- name    : GroundTheory.ProfCoh.homologyMap_hom_apply_eq_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:44:47.16836+00:00
-- url     : https://prove2.me/theorems/646b9cb4-26b6-50cf-930f-b62220fc7e97
-- title:
--   Prof Coh: homology Map hom apply eq self
-- statement:
--   The Prof Coh construction uses the homology Map hom apply eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L255-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L255-L262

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

theorem GroundTheory.ProfCoh.homologyMap_hom_apply_eq_self {P : CochainComplex (ModuleCat.{u} k) ℕ} (F : P ⟶ P) (m : ℕ)
    (h : ∀ z : P.cycles (m + 1), ∃ c : P.X m,
      (F.f (m + 1)).hom ((P.iCycles (m + 1)).hom z) - (P.iCycles (m + 1)).hom z = (P.d m (m + 1)).hom c)
    (y : P.homology (m + 1)) : (HomologicalComplex.homologyMap F (m + 1)).hom y = y := by sorry
