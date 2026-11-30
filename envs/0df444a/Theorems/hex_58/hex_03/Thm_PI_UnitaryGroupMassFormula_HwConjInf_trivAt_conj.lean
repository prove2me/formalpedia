-- Prove2me | Theorems.hex_58.hex_03.Thm_PI_UnitaryGroupMassFormula_HwConjInf_trivAt_conj
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.trivAt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:42:08.485584+00:00
-- url     : https://prove2.me/theorems/58038112-ab4e-4e75-9570-9492b7a73920
-- title:
--   Hw Conj Inf: triv At conj
-- statement:
--   The Hw Conj Inf construction uses the triv At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L88-L89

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

theorem PI.UnitaryGroupMassFormula.HwConjInf.trivAt_conj (τ : L →+* ℂ) (y : Vars L n → ℂ) (i j : Fin n) :
    trivAt τ y (ComplexEmbedding.conjugate τ, i, j) = if i = j then 1 else 0 := by sorry
