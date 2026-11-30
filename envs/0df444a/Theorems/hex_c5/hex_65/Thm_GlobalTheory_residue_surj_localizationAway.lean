-- Prove2me | Theorems.hex_c5.hex_65.Thm_GlobalTheory_residue_surj_localizationAway
-- name    : GlobalTheory.residue_surj_localizationAway
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:41.942416+00:00
-- url     : https://prove2.me/theorems/c565e8ac-e8c5-5379-ac44-24040c25a6e3
-- title:
--   Global Theory: residue surj localization Away
-- statement:
--   The Global Theory construction uses the residue surj localization Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveVectorQuadraticLevelMeasure.lean#L5-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveVectorQuadraticLevelMeasure.lean#L5-L38

import Mathlib
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveVectorQuadraticLevelMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.residue_surj_localizationAway : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (P : Ideal B), P.IsMaximal → ∀ (Q : Ideal D) (g : D), g ∉ Q → Q.comap (algebraMap B D) = P → (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) → ∀ a : Localization.Away g, ∃ b : B, a - algebraMap B (Localization.Away g) b ∈ Q.map (algebraMap D (Localization.Away g)) := by sorry
