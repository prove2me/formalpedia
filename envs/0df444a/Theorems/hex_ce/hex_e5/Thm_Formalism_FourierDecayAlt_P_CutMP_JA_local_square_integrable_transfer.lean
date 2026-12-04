-- Prove2me | Theorems.hex_ce.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_local_square_integrable_transfer
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.local_square_integrable_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:17.7605+00:00
-- url     : https://prove2.me/theorems/cee51f7c-cd57-59d1-9d86-3bbed0096804
-- title:
--   JA: local square integrable transfer
-- statement:
--   The JA construction uses the local square integrable transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalSquareIntegrableTransfer.lean#L17-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalSquareIntegrableTransfer.lean#L17-L126

import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_42.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalSquareIntegrableTransfer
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
open NumberField
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.local_square_integrable_transfer : LocalSquareIntegrableTransfer := by sorry
