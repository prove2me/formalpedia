-- Prove2me | Theorems.hex_9e.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCoefPf_keyS_esI
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCoefPf.keyS_esI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:11:04.924081+00:00
-- url     : https://prove2.me/theorems/9ea1e7dc-0db8-542b-aab9-8fb39786f0d7
-- title:
--   TVCoef Pf: key S es I
-- statement:
--   The TVCoef Pf construction uses the key S es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCoef.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCoef.lean#L34-L38

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_6d.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourTermExpansion
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCoef
import Theorems.hex_05.hex_c4.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_keyS_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.TVCoefPf
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.TVCoefPf.keyS_esI (a : Fin r) : C3.keyS k r (esI k r a) = a.val := by sorry
