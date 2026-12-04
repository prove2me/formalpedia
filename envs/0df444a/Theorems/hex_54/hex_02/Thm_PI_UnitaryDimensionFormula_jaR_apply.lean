-- Prove2me | Theorems.hex_54.hex_02.Thm_PI_UnitaryDimensionFormula_jaR_apply
-- name    : PI.UnitaryDimensionFormula.jaR_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:25:59.920228+00:00
-- url     : https://prove2.me/theorems/54020b99-af5e-5cb9-a856-50fb76464cca
-- title:
--   Unitary Dimension Formula: ja R apply
-- statement:
--   The Unitary Dimension Formula construction uses the ja R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAJacE.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAJacE.lean#L18-L19

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.MainNotions.S Polynomial
open PI PI.UnitaryDimensionFormula
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PI.UnitaryDimensionFormula.jaR_apply (a : Af F) : jaR F E a = (1 : E) ⊗ₜ[F] a := by sorry
