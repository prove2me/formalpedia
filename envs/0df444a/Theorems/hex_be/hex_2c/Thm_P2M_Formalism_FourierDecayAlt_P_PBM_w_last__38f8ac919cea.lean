-- Prove2me | Theorems.hex_be.hex_2c.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_w_last__38f8ac919cea
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_w_last__38f8ac919cea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:07.964063+00:00
-- url     : https://prove2.me/theorems/be2cdb2e-a02b-5660-ac73-c0e72cf14637
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM w last  38f8ac919cea: P2 M Formalism Fourier Decay Alt P PBM w last  38f8ac919cea
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM w last  38f8ac919cea construction uses the P2 M Formalism Fourier Decay Alt P PBM w last  38f8ac919cea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerCoordinateProd.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerCoordinateProd.lean#L62-L63

import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {r : ℕ} (w : Equiv.Perm (Fin (r + 1))) (w0 : Equiv.Perm (Fin r))

theorem P2M_Formalism_FourierDecayAlt_P_PBM_w_last__38f8ac919cea (hw : ∀ a : Fin r, w.symm a.castSucc = (w0.symm a).castSucc) : w (Fin.last r) = Fin.last r := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«w_last'» := P2M_Formalism_FourierDecayAlt_P_PBM_w_last__38f8ac919cea
