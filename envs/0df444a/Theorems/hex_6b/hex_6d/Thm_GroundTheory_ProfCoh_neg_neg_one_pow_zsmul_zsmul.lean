-- Prove2me | Theorems.hex_6b.hex_6d.Thm_GroundTheory_ProfCoh_neg_neg_one_pow_zsmul_zsmul
-- name    : GroundTheory.ProfCoh.neg_neg_one_pow_zsmul_zsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:23.142968+00:00
-- url     : https://prove2.me/theorems/6b6df647-0173-528a-985a-04acde61ddfb
-- title:
--   Prof Coh: neg neg one pow zsmul zsmul
-- statement:
--   The Prof Coh construction uses the neg neg one pow zsmul zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L85-L87

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep D] {N : ℕ}

theorem GroundTheory.ProfCoh.neg_neg_one_pow_zsmul_zsmul {A : Type*} [AddCommGroup A] (s : ℕ) (a : A) :
    (-(-1 : ℤ) ^ s) • ((-(-1 : ℤ) ^ s) • a) = a := by sorry
