-- Prove2me | Theorems.hex_8e.hex_e6.Thm_GroundTheory_ProfCoh_revCochain_two_apply
-- name    : GroundTheory.ProfCoh.revCochain_two_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:46.333434+00:00
-- url     : https://prove2.me/theorems/8ee68188-3580-520d-89c7-093b9cd15975
-- title:
--   Prof Coh: rev Cochain two apply
-- statement:
--   The Prof Coh construction uses the rev Cochain two apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L166-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L166-L179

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

theorem GroundTheory.ProfCoh.revCochain_two_apply (x : (Fin 2 → G) → A) (a b : G) :
    revCochain 2 x ![a, b] = -A.ρ (a * b) (x ![b⁻¹, a⁻¹]) := by sorry
