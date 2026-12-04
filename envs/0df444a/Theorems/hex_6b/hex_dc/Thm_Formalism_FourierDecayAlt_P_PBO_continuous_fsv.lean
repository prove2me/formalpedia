-- Prove2me | Theorems.hex_6b.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBO_continuous_fsv
-- name    : Formalism.FourierDecayAlt.P.PBO.continuous_fsv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:50:18.760238+00:00
-- url     : https://prove2.me/theorems/6bdc4092-4242-55e3-8867-275a4bcbff6f
-- title:
--   PBO: continuous fsv
-- statement:
--   The PBO construction uses the continuous fsv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L63-L66

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBO.continuous_fsv (s : ℂ) : Continuous (fun t : ℂ => fsv s t) := by sorry
