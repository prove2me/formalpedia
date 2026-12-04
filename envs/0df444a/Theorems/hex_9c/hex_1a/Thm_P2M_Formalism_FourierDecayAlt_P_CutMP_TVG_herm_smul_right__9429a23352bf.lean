-- Prove2me | Theorems.hex_9c.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_TVG_herm_smul_right__9429a23352bf
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_TVG_herm_smul_right__9429a23352bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:36.849395+00:00
-- url     : https://prove2.me/theorems/9c1aecdd-a830-5d39-b896-ccda9bd37ad2
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP TVG herm smul right  9429a23352bf: P2 M Formalism Fourier Decay Alt P Cut MP TVG herm smul right  9429a23352bf
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP TVG herm smul right  9429a23352bf construction uses the P2 M Formalism Fourier Decay Alt P Cut MP TVG herm smul right  9429a23352bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVRules.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVRules.lean#L99-L102

import Definitions.hex_ee.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpCut
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_a0.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVRules
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_TVG_herm_smul_right__9429a23352bf {k r : ℕ} (v w : Fin (2 * r + k + 1) → ℂ) (s : ℂ) :
    herm (Hpk k r) v (s • w) = star s * herm (Hpk k r) v w := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«TVG».«herm_smul_right'» := P2M_Formalism_FourierDecayAlt_P_CutMP_TVG_herm_smul_right__9429a23352bf
