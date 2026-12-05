-- Prove2me | Theorems.hex_c7.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_GV__0ca530816188
-- name    : P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_GV__0ca530816188
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:16.350701+00:00
-- url     : https://prove2.me/theorems/c7381583-e00a-5025-b51e-ee59a14cc5a5
-- title:
--   P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M GV  0ca530816188: P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M GV  0ca530816188
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M GV  0ca530816188 construction uses the P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M GV  0ca530816188 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L26-L27

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_GV__0ca530816188 {k a b : ℕ} (h : a = b) {g : B.Mat k a} (hg : g ∈ B.GV k a) : D.castM h g ∈ B.GV k b := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WirtingerOperators».«XiPf».«castM_GV'» := P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_GV__0ca530816188
