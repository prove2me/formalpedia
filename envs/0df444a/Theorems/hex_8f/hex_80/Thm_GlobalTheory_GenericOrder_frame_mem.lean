-- Prove2me | Theorems.hex_8f.hex_80.Thm_GlobalTheory_GenericOrder_frame_mem
-- name    : GlobalTheory.GenericOrder.frame_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:33:24.894957+00:00
-- url     : https://prove2.me/theorems/8f802eda-d5c4-4437-8f65-8d16bba2053d
-- title:
--   Generic Order: frame mem
-- statement:
--   The Generic Order construction uses the frame mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L127-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L127-L139

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder

theorem GlobalTheory.GenericOrder.frame_mem {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
    (Λ : Submodule (𝓞 E) S.V) {T : E} (F : LFlag S r T) (hL : IsLift Λ F) (hF : ∀ b, frame F b ∈ Λ)
    (b : Fin (r + 1)) : frame F b ∈ XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt} := by sorry
