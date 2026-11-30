-- Prove2me | Theorems.hex_81.hex_fd.Thm_Ad3_GA_Gr_SumBd_det_le
-- name    : Ad3.GA.Gr.SumBd.det_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:14.401122+00:00
-- url     : https://prove2.me/theorems/81fd37ad-50ef-5464-aadc-b13267bed07b
-- title:
--   Sum Bd: det le
-- statement:
--   The Sum Bd construction uses the det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthLoc.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthLoc.lean#L14-L27

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_39.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic.AutomorphicForm
open Ad3 Ad3.GA Ad3.GA.Gr
variable {E : Type*} [NormedField E] {c : ℝ}

theorem Ad3.GA.Gr.SumBd.det_le (hc : SumBd E c) {M : Matrix (Fin 3) (Fin 3) E} {m : ℝ} (hm : 0 ≤ m)
    (hM : ∀ i j, ‖M i j‖ ≤ m) : ‖M.det‖ ≤ c * m ^ 3 := by sorry
