-- Prove2me | Theorems.hex_b1.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_additivity_transfer
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.local_additivity_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:42.507756+00:00
-- url     : https://prove2.me/theorems/b1929373-3287-5753-9612-803c8cd1702f
-- title:
--   JA: local additivity transfer
-- statement:
--   The JA construction uses the local additivity transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocAdd.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocAdd.lean#L24-L50

import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
import Definitions.hex_2a.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.local_additivity_transfer : JALocAdd := by sorry
