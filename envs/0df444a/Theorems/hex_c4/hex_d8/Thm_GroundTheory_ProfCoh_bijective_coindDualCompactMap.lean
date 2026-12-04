-- Prove2me | Theorems.hex_c4.hex_d8.Thm_GroundTheory_ProfCoh_bijective_coindDualCompactMap
-- name    : GroundTheory.ProfCoh.bijective_coindDualCompactMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:47:56.63158+00:00
-- url     : https://prove2.me/theorems/c4d88f67-0ee5-5474-8d8c-28d4a6e47f3b
-- title:
--   Prof Coh: bijective coind Dual Compact Map
-- statement:
--   The Prof Coh construction uses the bijective coind Dual Compact Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L137-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L137-L152

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable {D}

theorem GroundTheory.ProfCoh.bijective_coindDualCompactMap (hD : ∀ d : D, n • d = 0) (U : OpenSubgroup G) (s : ℕ) :
    Function.Bijective (coindDualCompactMap φ hD U s) := by sorry
