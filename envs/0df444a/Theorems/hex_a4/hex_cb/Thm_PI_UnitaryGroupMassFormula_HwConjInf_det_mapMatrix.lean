-- Prove2me | Theorems.hex_a4.hex_cb.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_mapMatrix
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.det_mapMatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:37:58.558817+00:00
-- url     : https://prove2.me/theorems/a4cb0ad1-8ae5-46bb-8196-b1f55f4583ac
-- title:
--   Hw Conj Inf: det map Matrix
-- statement:
--   The Hw Conj Inf construction uses the det map Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L19-L20

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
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
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.det_mapMatrix (f : L →+* ℂ) (M : Matrix (Fin n) (Fin n) L) : (f.mapMatrix M).det = f M.det := by sorry
