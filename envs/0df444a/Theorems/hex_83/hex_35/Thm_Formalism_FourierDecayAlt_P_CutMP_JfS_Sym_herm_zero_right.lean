-- Prove2me | Theorems.hex_83.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_zero_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_zero_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:52.120354+00:00
-- url     : https://prove2.me/theorems/8335a2c5-98da-5909-9e13-a32a6f7fed48
-- title:
--   Sym: herm zero right
-- statement:
--   The Sym construction uses the herm zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L94-L95

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_75.hex_19.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_zero_right
import Theorems.hex_4a.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_zero_right
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_7d.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_zero_right
import Theorems.hex_df.hex_11.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_herm_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_zero_right (x : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) x 0 = 0 := by sorry
