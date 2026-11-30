-- Prove2me | Theorems.hex_a7.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P5_Rad__E_one_c86af374c3d2
-- name    : P2M_Formalism_FourierDecayAlt_P5_Rad__E_one_c86af374c3d2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:33.947923+00:00
-- url     : https://prove2.me/theorems/a73ae8b7-e64a-5ce3-b635-488b25b25e5b
-- title:
--   P2 M Formalism Fourier Decay Alt P5 Rad  E one c86af374c3d2: P2 M Formalism Fourier Decay Alt P5 Rad  E one c86af374c3d2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P5 Rad  E one c86af374c3d2 construction uses the P2 M Formalism Fourier Decay Alt P5 Rad  E one c86af374c3d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WCellMemOmPlus.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WCellMemOmPlus.lean#L29-L38

import Definitions.hex_cb.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfCk
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Rad
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P5_Rad__E_one_c86af374c3d2 (i j : ℕ) : PI.QnWCellW.μE (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j =
    if i < k + 1 ∧ j < k + 1 ∧ i = j then 1 else 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P5».«Rad».«μE_one» := P2M_Formalism_FourierDecayAlt_P5_Rad__E_one_c86af374c3d2
