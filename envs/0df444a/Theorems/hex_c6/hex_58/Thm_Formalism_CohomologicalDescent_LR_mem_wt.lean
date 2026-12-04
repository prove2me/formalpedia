-- Prove2me | Theorems.hex_c6.hex_58.Thm_Formalism_CohomologicalDescent_LR_mem_wt
-- name    : Formalism.CohomologicalDescent.LR.mem_wt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:32:57.962444+00:00
-- url     : https://prove2.me/theorems/c6586eb6-0f9f-574f-ad71-a3cad66473f9
-- title:
--   LR: mem wt
-- statement:
--   The LR construction uses the mem wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L55-L59

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LR.mem_wt (p q w : ℕ) (lam2 : Fin q → ℕ) (v : VQ p q w lam2) (κ : Fin p ⊕ Fin q → ℤ) :
    v ∈ (rationalBlockModuleSetting p q w lam2).wt κ ↔ ∀ a, EV p q w lam2 a a v = (κ a : ℚ) • v := by sorry
