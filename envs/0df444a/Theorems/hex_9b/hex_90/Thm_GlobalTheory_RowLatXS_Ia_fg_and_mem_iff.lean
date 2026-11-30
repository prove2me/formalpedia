-- Prove2me | Theorems.hex_9b.hex_90.Thm_GlobalTheory_RowLatXS_Ia_fg_and_mem_iff
-- name    : GlobalTheory.RowLatXS.Ia_fg_and_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:41.611142+00:00
-- url     : https://prove2.me/theorems/9b90919f-e7b9-57ec-aca8-010481b145ed
-- title:
--   Row Lat XS: Ia fg and mem iff
-- statement:
--   The Row Lat XS construction uses the Ia fg and mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagCoeffIdealOfLatticeFgAndMemIff.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagCoeffIdealOfLatticeFgAndMemIff.lean#L29-L69

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.RowLatXS

theorem GlobalTheory.RowLatXS.Ia_fg_and_mem_iff {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) (r : ℕ)
    (T : E) (F : Formalism.MainNotions.S.FlagG S r T) (Λ : Submodule (𝓞 E) S.V) (a : Fin r) (hΛ : Λ.FG) :
    (GlobalTheory.RowLatXS.Ia Λ F a).FG ∧ ∀ t : E, t ∈ GlobalTheory.RowLatXS.Ia Λ F a ↔
      ∃ x ∈ Λ, x ∈ F.Xa (a.val + 1) ∧ F.coefX x a = t := by sorry
