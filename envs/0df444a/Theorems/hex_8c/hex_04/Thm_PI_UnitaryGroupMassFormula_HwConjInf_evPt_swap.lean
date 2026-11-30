-- Prove2me | Theorems.hex_8c.hex_04.Thm_PI_UnitaryGroupMassFormula_HwConjInf_evPt_swap
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.evPt_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:29:47.917717+00:00
-- url     : https://prove2.me/theorems/8c04af68-a7a7-4841-9d06-047a0bcfffde
-- title:
--   Hw Conj Inf: ev Pt swap
-- statement:
--   The Hw Conj Inf construction uses the ev Pt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/ConjugationSwap.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/ConjugationSwap.lean#L70-L80

import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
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
variable {n : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem PI.UnitaryGroupMassFormula.HwConjInf.evPt_swap (τ : L →+* ℂ) (U : GL (Fin n) ℂ) :
    evPt τ U ∘ ren = evPt (ComplexEmbedding.conjugate τ) (swapB U) := by sorry
