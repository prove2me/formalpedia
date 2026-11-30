-- Prove2me | Theorems.hex_6d.hex_1c.Thm_GlobalTheory_IsogConst_inQ_rescale
-- name    : GlobalTheory.IsogConst.inQ_rescale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:10:55.258424+00:00
-- url     : https://prove2.me/theorems/6d1c23f9-6026-52aa-b064-2214128c7567
-- title:
--   Isog Const: in Q rescale
-- statement:
--   The Isog Const construction uses the in Q rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicIsogenyConstantOfIsogenyFormula.lean#L58-L59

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
open PowerSeries

theorem GlobalTheory.IsogConst.inQ_rescale {f : PowerSeries ℂ} (hf : InQ f) {a : ℂ} (ha : a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) : InQ (rescale a f) := by sorry
