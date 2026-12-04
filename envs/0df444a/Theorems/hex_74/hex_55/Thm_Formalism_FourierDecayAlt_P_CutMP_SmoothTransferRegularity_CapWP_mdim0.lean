-- Prove2me | Theorems.hex_74.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_mdim0
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.mdim0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:20.754485+00:00
-- url     : https://prove2.me/theorems/7455d82b-3b57-5efb-ac6d-099996c4a0b7
-- title:
--   Cap WP: mdim0
-- statement:
--   The Cap WP construction uses the mdim0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L254-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L254-L254

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Theorems.hex_0f.hex_9e.Thm_Formalism_FourierDecayAlt_P_JFxB_mdim0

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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.mdim0 (k r : ℕ) : Q.mdim k r 0 = 2 * r + k + 1 := by sorry
