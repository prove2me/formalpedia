-- Prove2me | Theorems.hex_c6.hex_1a.Thm_Formalism_CohomologicalDescent_LR_xiOf_depth2
-- name    : Formalism.CohomologicalDescent.LR.xiOf_depth2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:48:50.025151+00:00
-- url     : https://prove2.me/theorems/c61a1713-c8dd-586c-9fcb-dddd0b63b184
-- title:
--   LR: xi Of depth2
-- statement:
--   The LR construction uses the xi Of depth2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/XiOfDepth2.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/XiOfDepth2.lean#L50-L54

import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast
import Definitions.hex_99.hex_63.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrcFockZeroRight
import Definitions.hex_be.hex_e5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_FsDivMem
import Definitions.hex_a1.hex_85.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LowerTriangularIntegral
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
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

theorem Formalism.CohomologicalDescent.LR.xiOf_depth2 {p q : ℕ} (ξ : Fin (p + q) → ℤ) (lam μ : Fin (p + q) → ℕ) :
    xiOf ξ ((fun a => (lam (idx p q a) : ℤ)) - fun a => (μ (idx p q a) : ℤ)) = LD.depth2 ξ lam μ := by sorry
