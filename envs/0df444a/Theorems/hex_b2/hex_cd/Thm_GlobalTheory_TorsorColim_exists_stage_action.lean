-- Prove2me | Theorems.hex_b2.hex_cd.Thm_GlobalTheory_TorsorColim_exists_stage_action
-- name    : GlobalTheory.TorsorColim.exists_stage_action
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:12.655171+00:00
-- url     : https://prove2.me/theorems/b2cde064-f57f-5b07-acbb-d3d618ab345f
-- title:
--   Torsor Colim: exists stage action
-- statement:
--   The Torsor Colim construction uses the exists stage action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L50-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L50-L119

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim

theorem GlobalTheory.TorsorColim.exists_stage_action {K : Type} [SmallCategory K] [IsFiltered K] {G : Type} [Monoid G]
    [Finite G] {R S : CommRingCat.{0}} (P E : K ⥤ CommRingCat.{0})
    (β : ∀ k, R ⟶ P.obj k) (φ : R ⟶ S) (hφ : φ.hom.FinitePresentation)
    (u : P ⟶ E) (v : (Functor.const _).obj S ⟶ E)
    (hpo : ∀ k, IsPushout φ (β k) (v.app k) (u.app k))
    (c : Cocone E) (hc : IsColimit c) (τ : G → (c.pt ⟶ c.pt)) (τ1 : τ 1 = 𝟙 _)
    (τm : ∀ g h, τ (g * h) = τ h ≫ τ g)
    (τu : ∀ g k, u.app k ≫ c.ι.app k ≫ τ g = u.app k ≫ c.ι.app k) :
    ∃ (m : K) (σ : G → (E.obj m ⟶ E.obj m)), σ 1 = 𝟙 _ ∧ (∀ g h, σ (g * h) = σ h ≫ σ g) ∧
      (∀ g, u.app m ≫ σ g = u.app m) ∧ ∀ g, σ g ≫ c.ι.app m = c.ι.app m ≫ τ g := by sorry
