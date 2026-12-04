-- Prove2me | Theorems.hex_be.hex_9b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumBd_of_chain
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.datumBd_of_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:28:50.064331+00:00
-- url     : https://prove2.me/theorems/be9b53f6-150b-504a-994c-0ac714c1229f
-- title:
--   JA: datum Bd of chain
-- statement:
--   The JA construction uses the datum Bd of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSnDatumBd.lean#L54-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSnDatumBd.lean#L54-L107

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_2b.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChain
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.datumBd_of_chain (hCh : SSn.ChainBd) : DatumBd := by sorry
