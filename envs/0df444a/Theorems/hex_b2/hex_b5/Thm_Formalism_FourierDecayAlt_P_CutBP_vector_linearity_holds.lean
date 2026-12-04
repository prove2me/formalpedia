-- Prove2me | Theorems.hex_b2.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_linearity_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.vector_linearity_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:53:26.418287+00:00
-- url     : https://prove2.me/theorems/b2b533e0-d15b-5e43-89aa-f0ccc775c131
-- title:
--   Cut BP: vector linearity holds
-- statement:
--   The Cut BP construction uses the vector linearity holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibVLin.lean#L17-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibVLin.lean#L17-L82

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_87.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibVLin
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

theorem Formalism.FourierDecayAlt.P.CutBP.vector_linearity_holds : NFVLin := by sorry
