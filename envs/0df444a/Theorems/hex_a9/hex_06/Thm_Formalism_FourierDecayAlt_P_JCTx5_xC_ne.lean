-- Prove2me | Theorems.hex_a9.hex_06.Thm_Formalism_FourierDecayAlt_P_JCTx5_xC_ne
-- name    : Formalism.FourierDecayAlt.P.JCTx5.xC_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:17:44.968962+00:00
-- url     : https://prove2.me/theorems/a9069f9b-c257-4f16-ba5f-28ccc5a46df3
-- title:
--   JCTx5: x C ne
-- statement:
--   The JCTx5 construction uses the x C ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L496-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L496-L519

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_70.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_ne
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx9_xC_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.JCTx5.xC_ne (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (y : ℝ) (hy : I.OnCut P.u P.u' l y)
    (e : ℝ) (he1 : -1 ≤ e) (he2 : e ≤ 1) (ρ : M.Ty P) : M.xC P ρ ((y + e : ℝ) : ℂ) ≠ 0 := by sorry
