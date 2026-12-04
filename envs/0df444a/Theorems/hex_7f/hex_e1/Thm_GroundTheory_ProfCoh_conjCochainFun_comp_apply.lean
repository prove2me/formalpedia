-- Prove2me | Theorems.hex_7f.hex_e1.Thm_GroundTheory_ProfCoh_conjCochainFun_comp_apply
-- name    : GroundTheory.ProfCoh.conjCochainFun_comp_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:43.083807+00:00
-- url     : https://prove2.me/theorems/7fe1173e-4ff2-5eb2-a89d-6cde2503bd06
-- title:
--   Prof Coh: conj Cochain Fun comp apply
-- statement:
--   The Prof Coh construction uses the conj Cochain Fun comp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L238-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L238-L244

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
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
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.conjCochainFun_comp_apply (ι : H →* G) (x : G) {n : ℕ}
    (Z : (Fin n → G) → Rep.coind V.subtype N₂) (τ : Fin n → mackeySubgroup V ι x) :
    (conjCochainFun (Rep.coind V.subtype N₂) x⁻¹ Z (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x =
      (Z (⇑V.subtype ∘ ⇑(mackeyConj V ι x) ∘ τ)).1 1 := by sorry
