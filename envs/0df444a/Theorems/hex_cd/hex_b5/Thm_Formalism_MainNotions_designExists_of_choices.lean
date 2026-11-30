-- Prove2me | Theorems.hex_cd.hex_b5.Thm_Formalism_MainNotions_designExists_of_choices
-- name    : Formalism.MainNotions.designExists_of_choices
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:16:43.183135+00:00
-- url     : https://prove2.me/theorems/cdb56ed3-5659-554a-aa6f-6076751a78e5
-- title:
--   Main Notions: design Exists of choices
-- statement:
--   The Main Notions construction uses the design Exists of choices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L54-L68

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.designExists_of_choices {𝒞 : FamClass} {C0 : ℝ} {cT : ℝ → ℝ → ℝ} (hEx : DesignChoices 𝒞 C0 cT)
    (hTu : Closed 𝒞 fun {eps} Fm _ => cT eps Fm.CYL ≤ Fm.CTu → TuSize Fm)
    (hProv : Closed 𝒞 fun Fm _ => ChosenProviso Fm C0)
    (hThin : Closed 𝒞 fun Fm _ => BoxesF Fm → QDRowsF Fm → (∃ C5 : ℝ, 0 < C5 ∧ ChosenQD Fm C5) →
      ∃ c6 : ℝ, 0 < c6 ∧ ChosenThin Fm c6) : DesignExists 𝒞 C0 := by sorry
