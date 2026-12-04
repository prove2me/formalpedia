-- Prove2me | Theorems.hex_ae.hex_23.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsR_fst_neg
-- name    : Formalism.FourierDecayAlt.P.CutSE.rdsR_fst_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:20:47.743484+00:00
-- url     : https://prove2.me/theorems/ae23a77e-1380-5688-98ea-c86e00a9f6e3
-- title:
--   Cut SE: rds R fst neg
-- statement:
--   The Cut SE construction uses the rds R fst neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSARad.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSARad.lean#L60-L60

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_d3.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSARad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.CutSE.rdsR_fst_neg (a : Pr V) : (-a).1 = -a.1 := by sorry
