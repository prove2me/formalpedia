-- Prove2me | Theorems.hex_a9.hex_58.Thm_GlobalTheory_TorsorColim_exists_stage_eq
-- name    : GlobalTheory.TorsorColim.exists_stage_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:26:15.327639+00:00
-- url     : https://prove2.me/theorems/a95877d5-a9d8-5d8c-bb27-c85cf10ecccf
-- title:
--   Torsor Colim: exists stage eq
-- statement:
--   The Torsor Colim construction uses the exists stage eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodActionModelOfIsColimitFiltered.lean#L16-L32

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

theorem GlobalTheory.TorsorColim.exists_stage_eq {K : Type} [SmallCategory K] [IsFiltered K] {I : Type} [Finite I]
    {R S : CommRingCat.{0}} (E : K ⥤ CommRingCat.{0}) (α : (Functor.const _).obj R ⟶ E)
    (φ : R ⟶ S) (c : Cocone E) (hc : IsColimit c) (hφ : φ.hom.EssFiniteType) {k : K}
    (a b : I → (S ⟶ E.obj k)) (ha : ∀ i, φ ≫ a i = α.app k) (hb : ∀ i, φ ≫ b i = α.app k)
    (hab : ∀ i, a i ≫ c.ι.app k = b i ≫ c.ι.app k) :
    ∃ (m : K) (p : k ⟶ m), ∀ i, a i ≫ E.map p = b i ≫ E.map p := by sorry
