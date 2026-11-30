-- Prove2me | Theorems.hex_77.hex_fc.Thm_PI_UnitaryGroupMassFormula_HwConjInf_cay_eq
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.cay_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:03:20.454813+00:00
-- url     : https://prove2.me/theorems/77fcb437-49c9-5a37-a7ff-5d7339f091bc
-- title:
--   Hw Conj Inf: cay eq
-- statement:
--   The Hw Conj Inf construction uses the cay eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/CayMulConjTranspose.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/CayMulConjTranspose.lean#L59-L62

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.cay_eq (X : Matrix (Fin n) (Fin n) ℂ) :
    cay X = ((1 + X).det)⁻¹ • ((1 - X) * (1 + X).adjugate) := by sorry
