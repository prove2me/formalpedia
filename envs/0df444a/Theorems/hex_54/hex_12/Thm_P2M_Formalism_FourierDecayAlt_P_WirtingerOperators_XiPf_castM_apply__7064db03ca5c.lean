-- Prove2me | Theorems.hex_54.hex_12.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_apply__7064db03ca5c
-- name    : P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_apply__7064db03ca5c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:38.21351+00:00
-- url     : https://prove2.me/theorems/5412ed3a-2192-51ca-82c4-2d4d49dde6d4
-- title:
--   P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M apply  7064db03ca5c: P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M apply  7064db03ca5c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M apply  7064db03ca5c construction uses the P2 M Formalism Fourier Decay Alt P Wirtinger Operators Xi Pf cast M apply  7064db03ca5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean#L22-L24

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

theorem P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_apply__7064db03ca5c {k a b : ℕ} (h : a = b) (g : B.Mat k a) (p q : Fin (2 * b + k + 1)) :
    D.castM h g p q = g (Fin.cast (by omega) p) (Fin.cast (by omega) q) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WirtingerOperators».«XiPf».«castM_apply'» := P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_castM_apply__7064db03ca5c
