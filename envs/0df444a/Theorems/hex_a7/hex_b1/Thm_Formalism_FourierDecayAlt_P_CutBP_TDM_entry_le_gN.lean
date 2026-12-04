-- Prove2me | Theorems.hex_a7.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_entry_le_gN
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.entry_le_gN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:32.916089+00:00
-- url     : https://prove2.me/theorems/a7b186e9-e71d-56d5-ab01-53cfb77a3ae0
-- title:
--   TDM: entry le g N
-- statement:
--   The TDM construction uses the entry le g N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L50-L60

import Definitions.hex_e9.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDM
import Definitions.hex_72.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMSE
import Theorems.hex_10.hex_d5.Thm_CCRuleCW_entry_le_gN
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx3_entry_le_gN
import Theorems.hex_7d.hex_93.Thm_Formalism_FourierDecayAlt_P_ListSumSplittings_entry_le_gN
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN
import Theorems.hex_05.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_entry_le_gN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.entry_le_gN {k r : ℕ} (g : B.Mat k r) (i j : Fin (2 * r + k + 1)) : ‖g i j‖ ≤ B.gN g := by sorry
