-- Prove2me | Theorems.hex_9d.hex_63.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_bound_on_earlier_region
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.bound_on_earlier_region
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:50:54.003403+00:00
-- url     : https://prove2.me/theorems/9d6348c8-4869-5ddf-a26e-a4644eb500e8
-- title:
--   Standard Pairing Decay: bound on earlier region
-- statement:
--   The Standard Pairing Decay construction uses the bound on earlier region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BoundOnEarlierRegion.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BoundOnEarlierRegion.lean#L12-L21

import Definitions.hex_9a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLSubOneCcle
import Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
import Definitions.hex_87.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundOnEarlierRegion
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
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.bound_on_earlier_region : OnOldBound := by sorry
