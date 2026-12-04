-- Prove2me | Theorems.hex_60.hex_c4.Thm_GroundTheory_ProfCoh_CompactDualityHypotheses_bijective_compactDualityMap_coind
-- name    : GroundTheory.ProfCoh.CompactDualityHypotheses.bijective_compactDualityMap_coind
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:29.138328+00:00
-- url     : https://prove2.me/theorems/60c448aa-f9d2-5ead-8269-343cf794efb6
-- title:
--   Compact Duality Hypotheses: bijective compact Duality Map coind
-- statement:
--   The Compact Duality Hypotheses construction uses the bijective compact Duality Map coind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L209-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L209-L218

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
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactDualityHypotheses
variable (H : CompactDualityHypotheses φ n D t U₀)
include H

theorem GroundTheory.ProfCoh.CompactDualityHypotheses.bijective_compactDualityMap_coind (U : OpenSubgroup G) (hU : U ≤ U₀) {r s : ℕ}
    (h : r + s = 3) :
    Function.Bijective (compactDualityMap φ D h t
      (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) := by sorry
