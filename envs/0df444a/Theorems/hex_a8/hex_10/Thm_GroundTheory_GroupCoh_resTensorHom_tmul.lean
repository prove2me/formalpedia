-- Prove2me | Theorems.hex_a8.hex_10.Thm_GroundTheory_GroupCoh_resTensorHom_tmul
-- name    : GroundTheory.GroupCoh.resTensorHom_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T01:13:29.551638+00:00
-- url     : https://prove2.me/theorems/a810d71f-a35b-4bf1-a954-7d7ac9f1b3d4
-- title:
--   Group Coh: res Tensor Hom tmul
-- statement:
--   The Group Coh construction uses the res Tensor Hom tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CupFunctorial.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CupFunctorial.lean#L31-L33

import Mathlib
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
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
universe u
open CategoryTheory MonoidalCategory TensorProduct groupCohomology Rep
open GroundTheory GroundTheory.GroupCoh
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (f : G →* H) {A₁ A₂ : Rep k H} {B₁ B₂ : Rep k G} {p q n : ℕ}

theorem GroundTheory.GroupCoh.resTensorHom_tmul (φ₁ : res f A₁ ⟶ B₁) (φ₂ : res f A₂ ⟶ B₂) (a : A₁) (b : A₂) :
    (resTensorHom f φ₁ φ₂).hom (a ⊗ₜ[k] b : (A₁ ⊗ A₂ : Rep k H)) = φ₁.hom a ⊗ₜ[k] φ₂.hom b := by sorry
