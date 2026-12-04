-- Prove2me | Theorems.hex_7a.hex_0e.Thm_GroundTheory_ProfCoh_ptExact_local
-- name    : GroundTheory.ProfCoh.ptExact_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:02.33013+00:00
-- url     : https://prove2.me/theorems/7a0e5b73-3838-57e1-a8c6-3c8203b79d7a
-- title:
--   Prof Coh: pt Exact local
-- statement:
--   The Prof Coh construction uses the pt Exact local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L44-L47

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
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
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M]

theorem GroundTheory.ProfCoh.ptExact_local (r : ℕ) :
    Function.Exact (ptGlobalToLocal φ M r).hom (ptLocalToCompact φ M r).hom := by sorry
