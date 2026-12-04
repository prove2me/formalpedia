-- Prove2me | Theorems.hex_68.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutSE_radDecay_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutSE.radDecay_of_cut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:18.631593+00:00
-- url     : https://prove2.me/theorems/68aa8cff-2532-5800-91f9-1b079ba25948
-- title:
--   Cut SE: rad Decay of cut
-- statement:
--   The Cut SE construction uses the rad Decay of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L75-L92

import Definitions.hex_63.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_RDWave
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
import Definitions.hex_ce.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.radDecay_of_cut (hI : RDIdent) : RadDecay := by sorry
