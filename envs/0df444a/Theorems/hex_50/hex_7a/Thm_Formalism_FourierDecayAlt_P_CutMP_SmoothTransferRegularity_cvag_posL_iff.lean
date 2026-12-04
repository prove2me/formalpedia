-- Prove2me | Theorems.hex_50.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_cvag_posL_iff
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cvag_posL_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:22.872133+00:00
-- url     : https://prove2.me/theorems/507a5b61-d1c4-5a80-946e-3d1c4490f373
-- title:
--   Smooth Transfer Regularity: cvag pos L iff
-- statement:
--   The Smooth Transfer Regularity construction uses the cvag pos L iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorAsGenerators.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorAsGenerators.lean#L12-L13

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_49.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorAsGenerators
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cvag_posL_iff {k r : ℕ} (a b : Fin (Q.mdim k r 0)) : Q.posL k r 0 a = Q.posL k r 0 b ↔ a = b := by sorry
