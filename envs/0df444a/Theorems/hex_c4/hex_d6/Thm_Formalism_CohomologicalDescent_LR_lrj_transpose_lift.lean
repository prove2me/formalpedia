-- Prove2me | Theorems.hex_c4.hex_d6.Thm_Formalism_CohomologicalDescent_LR_lrj_transpose_lift
-- name    : Formalism.CohomologicalDescent.LR.lrj_transpose_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:41:43.463841+00:00
-- url     : https://prove2.me/theorems/c4d62e93-3f46-50b9-9b85-93bc6937d231
-- title:
--   LR: lrj transpose lift
-- statement:
--   The LR construction uses the lrj transpose lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LrjTransposeLift.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LrjTransposeLift.lean#L14-L16

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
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

theorem Formalism.CohomologicalDescent.LR.lrj_transpose_lift (p : ℕ) {q : ℕ} (ω : List (Fin q × Fin q × ℕ)) :
    transposeWord (liftWord p (transposeWord ω)) = liftWord p ω := by sorry
