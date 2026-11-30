-- Prove2me | Theorems.hex_85.hex_a0.Thm_Formalism_MainNotions_J_finrank_Mj_of_isot
-- name    : Formalism.MainNotions.J.finrank_Mj_of_isot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:14.132602+00:00
-- url     : https://prove2.me/theorems/85a01b3a-72fa-5fc8-8e44-dc6fa0c4f575
-- title:
--   J: finrank Mj of isot
-- statement:
--   The J construction uses the finrank Mj of isot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L86-L92

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.finrank_Mj_of_isot {R : Ranks} (D : Rows.Data R) (hI : Rows.IsotInternal D) (hR : Rows.IsotRank D)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ R.m) : Module.finrank ℂ (D.Mj j) = D.D0 := by sorry
