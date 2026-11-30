-- Prove2me | Theorems.hex_d1.hex_5f.Thm_PI_UnitaryGroupMassFormula_HwConjInf_Rm_continuousAt
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.Rm_continuousAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:09.390134+00:00
-- url     : https://prove2.me/theorems/d15f4c17-7ddf-5ae5-88c0-ba5b62efdd2d
-- title:
--   Hw Conj Inf: Rm continuous At
-- statement:
--   The Hw Conj Inf construction uses the Rm continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GeneralLinearReduction.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GeneralLinearReduction.lean#L32-L35

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.Rm_continuousAt {n : ℕ} {ι : Type} (Q : ι → ι → MvPolynomial (Bool × Fin n × Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) : ContinuousAt (Rm Q) M := by sorry
