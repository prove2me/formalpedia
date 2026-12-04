-- Prove2me | Theorems.hex_85.hex_c6.Thm_Formalism_FourierDecayAlt_P_pb_radHead_of
-- name    : Formalism.FourierDecayAlt.P.pb_radHead_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:44:11.898813+00:00
-- url     : https://prove2.me/theorems/85c69c44-c414-5eb9-94ae-1b7b8a109403
-- title:
--   P: pb rad Head of
-- statement:
--   The P construction uses the pb rad Head of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbRadHeadOf.lean#L72-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbRadHeadOf.lean#L72-L143

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialTransportPlus
import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBP

theorem Formalism.FourierDecayAlt.P.pb_radHead_of (hOne : PBO.FormOne) (hZN : PBO.ZetaNormExists) (hHP : HeadPic) : KB.RadHead := by sorry
