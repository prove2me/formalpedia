-- Prove2me | Theorems.hex_71.hex_72.Thm_Formalism_CohomologicalDescent_LR_der_hw_raise
-- name    : Formalism.CohomologicalDescent.LR.der_hw_raise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:31:07.655831+00:00
-- url     : https://prove2.me/theorems/7172872e-9bd9-519c-ad61-98516537867d
-- title:
--   LR: der hw raise
-- statement:
--   The LR construction uses the der hw raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightMemWZero.lean#L85-L87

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

theorem Formalism.CohomologicalDescent.LR.der_hw_raise {r : ℕ} (ν : Fin r → ℕ) (a b : Fin r) (hab : a < b) : der r r a b (hw ℚ le_rfl ν) = 0 := by sorry
