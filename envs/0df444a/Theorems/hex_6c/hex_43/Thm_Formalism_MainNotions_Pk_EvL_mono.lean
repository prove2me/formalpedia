-- Prove2me | Theorems.hex_6c.hex_43.Thm_Formalism_MainNotions_Pk_EvL_mono
-- name    : Formalism.MainNotions.Pk.EvL.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:45:59.572064+00:00
-- url     : https://prove2.me/theorems/6c43eea0-4b3c-483e-9fe0-73d55e459d3a
-- title:
--   Ev L: mono
-- statement:
--   The Ev L construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/EvSplit.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/EvSplit.lean#L19-L22

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_e4.hex_bd.Def_Formalism_SharpRestriction_SmoothDesignExistence_EvSplit
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono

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

theorem Formalism.MainNotions.Pk.EvL.mono {eps : ℝ} {Fm : FamP eps} {P Q : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (hP : EvL Fm P)
    (h : ∀ x hx i, P x hx i → Q x hx i) : EvL Fm Q := by sorry
