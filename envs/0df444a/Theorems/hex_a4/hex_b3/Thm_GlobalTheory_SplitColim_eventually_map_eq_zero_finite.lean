-- Prove2me | Theorems.hex_a4.hex_b3.Thm_GlobalTheory_SplitColim_eventually_map_eq_zero_finite
-- name    : GlobalTheory.SplitColim.eventually_map_eq_zero_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:46.48942+00:00
-- url     : https://prove2.me/theorems/a4b3eae6-b14f-484d-899f-cd311afa418f
-- title:
--   Split Colim: eventually map eq zero finite
-- statement:
--   The Split Colim construction uses the eventually map eq zero finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLateSplitOfFilteredColimit.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLateSplitOfFilteredColimit.lean#L21-L40

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLateSplitOfFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitColim
variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{0}} {c : Cocone F}

theorem GlobalTheory.SplitColim.eventually_map_eq_zero_finite (hc : IsColimit c) {k : J} {κ : Type} [Fintype κ]
    (x : κ → F.obj k) (hx : ∀ i, (c.ι.app k).hom (x i) = 0) :
    ∃ (k₀ : J) (f₀ : k ⟶ k₀), ∀ (k' : J) (f : k₀ ⟶ k') (i : κ), (F.map (f₀ ≫ f)).hom (x i) = 0 := by sorry
