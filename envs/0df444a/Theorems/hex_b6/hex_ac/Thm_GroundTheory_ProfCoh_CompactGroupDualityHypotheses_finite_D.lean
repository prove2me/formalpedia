-- Prove2me | Theorems.hex_b6.hex_ac.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_finite_D
-- name    : GroundTheory.ProfCoh.CompactGroupDualityHypotheses.finite_D
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:00.933348+00:00
-- url     : https://prove2.me/theorems/b6ac32b7-8f70-5aa1-8d01-6e8d3eb3abda
-- title:
--   Compact Group Duality Hypotheses: finite D
-- statement:
--   The Compact Group Duality Hypotheses construction uses the finite D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L194-L195

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable {φ} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
  (H : CompactGroupDualityHypotheses φ n D t U₀)
include H

theorem GroundTheory.ProfCoh.CompactGroupDualityHypotheses.finite_D : Finite D := by sorry
