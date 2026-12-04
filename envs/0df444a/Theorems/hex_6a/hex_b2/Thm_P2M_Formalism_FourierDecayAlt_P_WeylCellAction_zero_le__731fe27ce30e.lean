-- Prove2me | Theorems.hex_6a.hex_b2.Thm_P2M_Formalism_FourierDecayAlt_P_WeylCellAction_zero_le__731fe27ce30e
-- name    : P2M_Formalism_FourierDecayAlt_P_WeylCellAction_zero_le__731fe27ce30e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:08:34.066192+00:00
-- url     : https://prove2.me/theorems/6ab2c004-2a27-551c-92d3-19919b0e7bb6
-- title:
--   P2 M Formalism Fourier Decay Alt P Weyl Cell Action zero le  731fe27ce30e: P2 M Formalism Fourier Decay Alt P Weyl Cell Action zero le  731fe27ce30e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Weyl Cell Action zero le  731fe27ce30e construction uses the P2 M Formalism Fourier Decay Alt P Weyl Cell Action zero le  731fe27ce30e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellMulVecBasis.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellMulVecBasis.lean#L55-L56

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WeylCellAction
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_WeylCellAction_zero_le__731fe27ce30e (i : Fin (r + 1)) : (0 : Fin (r + 1)) ≤ i := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WeylCellAction».«zero_le'» := P2M_Formalism_FourierDecayAlt_P_WeylCellAction_zero_le__731fe27ce30e
