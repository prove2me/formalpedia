-- Prove2me | Theorems.hex_8c.hex_97.Thm_Formalism_FourierDecayAlt_P_CutBP_domination_measurability_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.domination_measurability_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:17:14.054425+00:00
-- url     : https://prove2.me/theorems/8c97dd17-baba-5f9e-928e-029d4df252af
-- title:
--   Cut BP: domination measurability holds
-- statement:
--   The Cut BP construction uses the domination measurability holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFMainS.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFMainS.lean#L17-L34

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_27.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENFMainS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.domination_measurability_holds : NFDomMeas := by sorry
