-- Prove2me | Theorems.hex_5f.hex_73.Thm_PI_UnitaryGroupMassFormula_HwConjInf_vmul_ratPt
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.vmul_ratPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:27.82035+00:00
-- url     : https://prove2.me/theorems/5f738797-1221-47e8-acea-e2d4ee11a287
-- title:
--   Hw Conj Inf: vmul rat Pt
-- statement:
--   The Hw Conj Inf construction uses the vmul rat Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L136-L138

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

theorem PI.UnitaryGroupMassFormula.HwConjInf.vmul_ratPt (γ₀ δ₀ : Matrix (Fin n) (Fin n) L) : vmul (ratPt γ₀) (ratPt δ₀) = ratPt (γ₀ * δ₀) := by sorry
