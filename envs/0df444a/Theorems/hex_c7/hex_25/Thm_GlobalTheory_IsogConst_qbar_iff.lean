-- Prove2me | Theorems.hex_c7.hex_25.Thm_GlobalTheory_IsogConst_qbar_iff
-- name    : GlobalTheory.IsogConst.qbar_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:54.212904+00:00
-- url     : https://prove2.me/theorems/c725b3c5-8fbc-53ee-8b48-873856aa8741
-- title:
--   Isog Const: qbar iff
-- statement:
--   The Isog Const construction uses the qbar iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L11-L11

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_d8.hex_50.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_HasSecondLogDeriv
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogConst

theorem GlobalTheory.IsogConst.qbar_iff (x : ℂ) : x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ↔ IsAlgebraic ℚ x := by sorry
