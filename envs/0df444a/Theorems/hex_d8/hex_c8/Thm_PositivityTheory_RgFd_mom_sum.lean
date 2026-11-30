-- Prove2me | Theorems.hex_d8.hex_c8.Thm_PositivityTheory_RgFd_mom_sum
-- name    : PositivityTheory.RgFd.mom_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T09:02:56.16142+00:00
-- url     : https://prove2.me/theorems/d8c838a3-a464-57c1-be43-6b938f02660e
-- title:
--   Rg Fd: mom sum
-- statement:
--   The Rg Fd construction uses the mom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/MomentRecursion/MomStep.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/MomentRecursion/MomStep.lean#L34-L48

import Definitions.hex_a5.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_MomB
import Definitions.hex_4f.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_MomentRecursion_MomStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open PositivityTheory PositivityTheory.RgFd

theorem PositivityTheory.RgFd.mom_sum {A : Type} [MeasurableSpace A] (m : Measure A) {W : A → ℝ} (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    m {x | 0 < W x} = ∑' M : ℕ, ∫⁻ x, ENNReal.ofReal (W x ^ 1 * (1 - W x) ^ M) ∂m := by sorry
