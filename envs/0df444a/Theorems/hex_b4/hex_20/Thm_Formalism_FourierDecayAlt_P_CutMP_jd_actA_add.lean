-- Prove2me | Theorems.hex_b4.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_jd_actA_add
-- name    : Formalism.FourierDecayAlt.P.CutMP.jd_actA_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:12:01.664208+00:00
-- url     : https://prove2.me/theorems/b42057e3-7140-590e-ade8-d1fe561c9ee8
-- title:
--   Cut MP: jd act A add
-- statement:
--   The Cut MP construction uses the jd act A add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDAsm.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDAsm.lean#L16-L21

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.jd_actA_add (a b : MA.A P (MA.DQ P)) (x : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (a + b) x = MA.actA P a x + MA.actA P b x := by sorry
