-- Prove2me | Theorems.hex_a5.hex_8d.Thm_PI_Dv_Tr_rank_one_sandwich
-- name    : PI.Dv.Tr.rank_one_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:30:47.945549+00:00
-- url     : https://prove2.me/theorems/a58dca76-d246-57ba-8f1d-0fe58cc045eb
-- title:
--   Tr: rank one sandwich
-- statement:
--   The Tr construction uses the rank one sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdempotentTransfer/PerSAlg.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdempotentTransfer/PerSAlg.lean#L18-L36

import Mathlib
import Definitions.hex_77.hex_1a.Def_Formalism_PeriodIntegrals_SameFormAllLevels
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Definitions.hex_9f.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv Module
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem PI.Dv.Tr.rank_one_sandwich (p : Module.End K W) (_hp : p * p = p) (h1 : finrank K (LinearMap.range p) = 1)
    (X : Module.End K W) : ∃ c : K, p * X * p = c • p := by sorry
