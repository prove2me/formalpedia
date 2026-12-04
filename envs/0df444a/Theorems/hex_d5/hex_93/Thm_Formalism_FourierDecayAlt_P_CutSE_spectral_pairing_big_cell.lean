-- Prove2me | Theorems.hex_d5.hex_93.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_pairing_big_cell
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_big_cell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:37:12.063775+00:00
-- url     : https://prove2.me/theorems/d5939d16-233e-5716-96a9-34e862510967
-- title:
--   Cut SE: spectral pairing big cell
-- statement:
--   The Cut SE construction uses the spectral pairing big cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPEOm.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPEOm.lean#L34-L46

import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_f2.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPEOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_big_cell : RDSPEOm := by sorry
