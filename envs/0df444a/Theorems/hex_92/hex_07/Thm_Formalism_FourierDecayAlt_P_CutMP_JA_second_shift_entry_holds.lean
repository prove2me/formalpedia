-- Prove2me | Theorems.hex_92.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_second_shift_entry_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_entry_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:18:54.250133+00:00
-- url     : https://prove2.me/theorems/9207aece-c372-5c6c-84dc-fa4104fa47a1
-- title:
--   JA: second shift entry holds
-- statement:
--   The JA construction uses the second shift entry holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSEntry.lean#L30-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSEntry.lean#L30-L91

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_66.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCore
import Definitions.hex_19.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLMat
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
open SSEn

theorem Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_entry_holds : SSn.Rep.Core.SSEntry := by sorry
