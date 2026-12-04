-- Prove2me | Theorems.hex_b1.hex_df.Thm_Formalism_MainNotions_Inhab_wj_ej
-- name    : Formalism.MainNotions.Inhab.wj_ej
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:23:48.47471+00:00
-- url     : https://prove2.me/theorems/b1df20e8-fc4f-5151-a3b9-8b1b602f7603
-- title:
--   Inhab: wj ej
-- statement:
--   The Inhab construction uses the wj ej property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SecondTorsionCardPos.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SecondTorsionCardPos.lean#L11-L11

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_71.hex_35.Def_Formalism_SharpRestriction_InertJacobiLevels_SecondTorsionCardPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField

theorem Formalism.MainNotions.Inhab.wj_ej (D : D7) (j : ℕ) (τ : D.what₂.Tau) : wj D j τ = ej D.R (D.hc τ) j := by sorry
