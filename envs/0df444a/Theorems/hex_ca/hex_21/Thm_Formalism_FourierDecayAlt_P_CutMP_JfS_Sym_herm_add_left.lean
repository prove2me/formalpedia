-- Prove2me | Theorems.hex_ca.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_add_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:15:56.759751+00:00
-- url     : https://prove2.me/theorems/ca216cb1-9758-53cc-a1f8-ee4e65f1083d
-- title:
--   Sym: herm add left
-- statement:
--   The Sym construction uses the herm add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L71-L73

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_d6.hex_e6.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_left
import Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_left
import Theorems.hex_62.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_left
import Theorems.hex_f7.hex_fb.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_add_left
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_ce.hex_d2.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_add_left
import Theorems.hex_0d.hex_cc.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_add_left
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_6f.hex_75.Thm_PI_StabSplit_UnipW_herm_add_left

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_add_left (x x' y : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (x + x') y = herm (Hpk k r) x y + herm (Hpk k r) x' y := by sorry
