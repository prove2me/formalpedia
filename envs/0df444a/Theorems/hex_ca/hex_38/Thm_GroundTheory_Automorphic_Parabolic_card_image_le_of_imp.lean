-- Prove2me | Theorems.hex_ca.hex_38.Thm_GroundTheory_Automorphic_Parabolic_card_image_le_of_imp
-- name    : GroundTheory.Automorphic.Parabolic.card_image_le_of_imp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:26.232019+00:00
-- url     : https://prove2.me/theorems/ca3834c5-5bd2-5151-aae5-00218a75e00d
-- title:
--   Parabolic: card image le of imp
-- statement:
--   The Parabolic construction uses the card image le of imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L280-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L280-L291

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.Parabolic.card_image_le_of_imp {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (h : ∀ a b, f a = f b → g a = g b) :
    (Finset.univ.image g).card ≤ (Finset.univ.image f).card := by sorry
