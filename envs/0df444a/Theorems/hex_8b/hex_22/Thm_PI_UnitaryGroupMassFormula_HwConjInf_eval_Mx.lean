-- Prove2me | Theorems.hex_8b.hex_22.Thm_PI_UnitaryGroupMassFormula_HwConjInf_eval_Mx
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.eval_Mx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:13:13.609823+00:00
-- url     : https://prove2.me/theorems/8b22d7ca-ef73-4d97-90db-456438b6633f
-- title:
--   Hw Conj Inf: eval Mx
-- statement:
--   The Hw Conj Inf construction uses the eval Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensitySecondBound.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensitySecondBound.lean#L20-L23

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix MvPolynomial
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.eval_Mx (Y : InfinitePlace L → Matrix (Fin n) (Fin n) ℂ) (w : InfinitePlace L) :
    (eval (coords Y)).mapMatrix (Mx w) = Y w := by sorry
