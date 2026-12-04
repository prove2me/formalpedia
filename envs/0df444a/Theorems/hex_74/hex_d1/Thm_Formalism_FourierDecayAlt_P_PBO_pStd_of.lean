-- Prove2me | Theorems.hex_74.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBO_pStd_of
-- name    : Formalism.FourierDecayAlt.P.PBO.pStd_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:52:12.574976+00:00
-- url     : https://prove2.me/theorems/74d1990f-0765-5975-a478-aa4ad5ff9835
-- title:
--   PBO: p Std of
-- statement:
--   The PBO construction uses the p Std of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L288-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L288-L294

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBO.pStd_of (hRH : KB.RadHead) (hHT : KB.HeadTop) (hOne : FormOne) (hZN : ZetaNormExists)
    (hTC : TopContOn) : KB.PStd := by sorry
