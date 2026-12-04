-- Prove2me | Theorems.hex_b9.hex_f0.Thm_Formalism_MainNotions_Inhab_dGamDef_of
-- name    : Formalism.MainNotions.Inhab.dGamDef_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:20:43.225154+00:00
-- url     : https://prove2.me/theorems/b9f0975d-2b26-54e3-bf3f-4a3e53296269
-- title:
--   Inhab: d Gam Def of
-- statement:
--   The Inhab construction uses the d Gam Def of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNew.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNew.lean#L35-L38

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct

theorem Formalism.MainNotions.Inhab.dGamDef_of (D : D7) (h : ∀ u μ, (D.chTw u μ).DGam = (D.mem D.u₀).C.DGam) : DGamDef D := by sorry
