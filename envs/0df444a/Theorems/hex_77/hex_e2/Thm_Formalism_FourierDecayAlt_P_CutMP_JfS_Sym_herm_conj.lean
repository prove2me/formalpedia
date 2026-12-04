-- Prove2me | Theorems.hex_77.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_conj
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:00.830252+00:00
-- url     : https://prove2.me/theorems/77e2447a-8d3c-5d9d-a273-1f0a7d211395
-- title:
--   Sym: herm conj
-- statement:
--   The Sym construction uses the herm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L65-L71

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
import Theorems.hex_ff.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_conj
import Theorems.hex_cc.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_conj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_a1.hex_d2.Thm_PI_PolynomialProperness_CoreW_herm_conj
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_conj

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_conj (y w : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) y w = star (herm (Hpk k r) w y) := by sorry
