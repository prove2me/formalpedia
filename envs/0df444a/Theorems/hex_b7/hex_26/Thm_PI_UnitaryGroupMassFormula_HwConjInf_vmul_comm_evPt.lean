-- Prove2me | Theorems.hex_b7.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_vmul_comm_evPt
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.vmul_comm_evPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:04:00.645222+00:00
-- url     : https://prove2.me/theorems/b726a377-941a-4989-8d87-468385bd9aa5
-- title:
--   Hw Conj Inf: vmul comm ev Pt
-- statement:
--   The Hw Conj Inf construction uses the vmul comm ev Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L112-L123

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.vmul_comm_evPt (τ : L →+* ℂ) (y : Vars L n → ℂ)
    (hy : ∀ i j, y (τ, i, j) = (if i = j then 1 else 0) ∧ y (ComplexEmbedding.conjugate τ, i, j) = (if i = j then 1 else 0))
    (g : GL (Fin n) ℂ) : vmul y (evPt τ g) = vmul (evPt τ g) y := by sorry
