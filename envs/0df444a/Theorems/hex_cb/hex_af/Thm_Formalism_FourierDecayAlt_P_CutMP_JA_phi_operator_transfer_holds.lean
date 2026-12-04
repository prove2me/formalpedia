-- Prove2me | Theorems.hex_cb.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_phi_operator_transfer_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.phi_operator_transfer_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:26.044016+00:00
-- url     : https://prove2.me/theorems/cbaf925a-4d52-5bc9-9371-0df32c80d81c
-- title:
--   JA: phi operator transfer holds
-- statement:
--   The JA construction uses the phi operator transfer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPhi.lean#L66-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPhi.lean#L66-L145

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_b7.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFF
import Definitions.hex_32.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.phi_operator_transfer_holds : JAPhiOp := by sorry
