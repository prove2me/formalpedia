-- Prove2me | Theorems.hex_a1.hex_d7.Thm_GroundTheory_ProfCoh_PoitouTateDualityHypotheses_bijective_ptShaPairing
-- name    : GroundTheory.ProfCoh.PoitouTateDualityHypotheses.bijective_ptShaPairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:10:26.311497+00:00
-- url     : https://prove2.me/theorems/a1d758a6-4cc2-5ed0-b3a0-92a813c109e7
-- title:
--   Poitou Tate Duality Hypotheses: bijective pt Sha Pairing
-- statement:
--   The Poitou Tate Duality Hypotheses construction uses the bijective pt Sha Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/General.lean#L182-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/General.lean#L182-L217

import Mathlib
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
import Definitions.hex_d8.hex_4b.Def_GroundTheory_ProfiniteCohomology_PoitouTate_General
import Theorems.hex_98.hex_c5.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_bijective_ptShaPairing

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateDualityHypotheses
variable {φ D t inv} (P : PoitouTateDualityHypotheses φ D t inv)
include P

theorem GroundTheory.ProfCoh.PoitouTateDualityHypotheses.bijective_ptShaPairing (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (ptShaPairing φ D M t) := by sorry
