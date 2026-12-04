-- Prove2me | Theorems.hex_b7.hex_3a.Thm_GroundTheory_ProfCoh_eq_zero_of_neg_neg_one_pow_zsmul
-- name    : GroundTheory.ProfCoh.eq_zero_of_neg_neg_one_pow_zsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:41.037306+00:00
-- url     : https://prove2.me/theorems/b73a3648-a1d1-5628-8df5-6f4acc7fcc19
-- title:
--   Prof Coh: eq zero of neg neg one pow zsmul
-- statement:
--   The Prof Coh construction uses the eq zero of neg neg one pow zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L81-L83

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

theorem GroundTheory.ProfCoh.eq_zero_of_neg_neg_one_pow_zsmul {A : Type*} [AddCommGroup A] (s : ℕ) {a : A}
    (ha : (-(-1 : ℤ) ^ s) • a = 0) : a = 0 := by sorry
