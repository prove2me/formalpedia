-- Prove2me | Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_J_finrank_Zj_of_injective
-- name    : Formalism.MainNotions.J.finrank_Zj_of_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:27:43.75774+00:00
-- url     : https://prove2.me/theorems/997f350f-1666-4ea8-808c-51bc6801d157
-- title:
--   J: finrank Zj of injective
-- statement:
--   The J construction uses the finrank Zj of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVa.lean#L62-L65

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

theorem Formalism.MainNotions.J.finrank_Zj_of_injective {R : Ranks} (D : Rows.Data R) (μ : D.Tup) (j : ℕ)
    (h : Function.Injective (D.thetaT μ j)) :
    Module.finrank ℂ (D.Zj μ j) = Module.finrank ℂ (D.Mj j) := by sorry
