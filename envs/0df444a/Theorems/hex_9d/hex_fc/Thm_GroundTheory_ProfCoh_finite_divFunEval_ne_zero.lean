-- Prove2me | Theorems.hex_9d.hex_fc.Thm_GroundTheory_ProfCoh_finite_divFunEval_ne_zero
-- name    : GroundTheory.ProfCoh.finite_divFunEval_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:49:29.320489+00:00
-- url     : https://prove2.me/theorems/9dfc5b7a-1377-5569-acca-a95f420db260
-- title:
--   Prof Coh: finite div Fun Eval ne zero
-- statement:
--   The Prof Coh construction uses the finite div Fun Eval ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/DivisorModuleSupport.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/DivisorModuleSupport.lean#L16-L39

import Mathlib
import Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_a1.hex_2b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModuleSupport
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
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {I : Type} {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  (φ : ∀ i, H i →* G) (hφ : ∀ i, Continuous (φ i)) (A : Type) [AddCommGroup A]

theorem GroundTheory.ProfCoh.finite_divFunEval_ne_zero (n : ℕ) (x : cohomology (divFunRep φ A) n) :
    {i | (cohomologyMapAlong (φ i) (hφ i) (divFunEval φ A i) n).hom x ≠ 0}.Finite := by sorry
