-- Prove2me | Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono
-- name    : Formalism.MainNotions.Pk.EvD.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:55:13.731032+00:00
-- url     : https://prove2.me/theorems/cdfcf254-90f0-4fcc-ae7b-c19a3c15c288
-- title:
--   Ev D: mono
-- statement:
--   The Ev D construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/DGamSmooth.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/DGamSmooth.lean#L17-L19

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions

theorem Formalism.MainNotions.Pk.EvD.mono {eps : ℝ} {Fm : FamP eps} {P Q : D7 → Prop} (hP : EvD Fm P) (h : ∀ D, P D → Q D) : EvD Fm Q := by sorry
