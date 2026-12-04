-- Prove2me | Theorems.hex_76.hex_67.Thm_Formalism_CohomologicalDescent_LR_der_hw_lower
-- name    : Formalism.CohomologicalDescent.LR.der_hw_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:40:39.273539+00:00
-- url     : https://prove2.me/theorems/76673679-abb3-589b-a3f3-e960524f2a00
-- title:
--   LR: der hw lower
-- statement:
--   The LR construction uses the der hw lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L89-L101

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

theorem Formalism.CohomologicalDescent.LR.der_hw_lower {r : ℕ} (ν : Fin r → ℕ) (hν : Antitone ν) (a b : Fin r) (hab : a < b) (he : ν a = ν b) :
    der r r b a (hw ℚ le_rfl ν) = 0 := by sorry
