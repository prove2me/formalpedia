-- Prove2me | Theorems.hex_63.hex_88.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_waveDiffForm_of
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.waveDiffForm_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:34:00.417913+00:00
-- url     : https://prove2.me/theorems/63889303-fc7d-58a5-b724-dac2539a1f38
-- title:
--   Standard Pairing Decay: wave Diff Form of
-- statement:
--   The Standard Pairing Decay construction uses the wave Diff Form of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveDiffFormOf.lean#L24-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveDiffFormOf.lean#L24-L176

import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.waveDiffForm_of (hO : OnOldBound) : PBO.WaveDiffForm := by sorry
