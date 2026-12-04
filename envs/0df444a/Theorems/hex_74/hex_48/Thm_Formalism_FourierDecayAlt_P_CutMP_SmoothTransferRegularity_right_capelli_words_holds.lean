-- Prove2me | Theorems.hex_74.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_right_capelli_words_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_capelli_words_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:04.740731+00:00
-- url     : https://prove2.me/theorems/74482d05-bfff-51ce-aefd-33c21e4e67fd
-- title:
--   Smooth Transfer Regularity: right capelli words holds
-- statement:
--   The Smooth Transfer Regularity construction uses the right capelli words holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L311-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L311-L334

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open CapWP

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_capelli_words_holds : CapRWordsOfParts := by sorry
