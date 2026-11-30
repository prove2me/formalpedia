-- Prove2me | Theorems.hex_91.hex_e5.Thm_GlobalTheory_HondaFunEq_coeff_ltLog_of_not
-- name    : GlobalTheory.HondaFunEq.coeff_ltLog_of_not
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:28:52.624292+00:00
-- url     : https://prove2.me/theorems/91e5d531-6647-4941-ab71-2f69658ddded
-- title:
--   Honda Fun Eq: coeff lt Log of not
-- statement:
--   The Honda Fun Eq construction uses the coeff lt Log of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L46-L48

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_2d.hex_e8.Def_Formalism_TorsionNormIteration_LubinTateExample
import Definitions.hex_66.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaFunEq
variable {K : Type} [NormedField K]

theorem GlobalTheory.HondaFunEq.coeff_ltLog_of_not (l : ℕ) {n : ℕ} (h : ¬ ∃ j : ℕ, n = (l ^ 2) ^ j) :
    coeff n (ltLog K l) = 0 := by sorry
