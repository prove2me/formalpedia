-- Prove2me | Theorems.hex_d4.hex_4c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_pow_mul_o_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.pow_mul_o_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:00.205748+00:00
-- url     : https://prove2.me/theorems/d44cacd1-1b2c-557a-bed7-74bcf2927375
-- title:
--   Pf: pow mul o le
-- statement:
--   The Pf construction uses the pow mul o le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L384-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L384-L404

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.pow_mul_o_le (hp : 0 < p) (hr : 0 < r) (ha : 0 ≤ X.a) (j x : ℤ) :
    (p : ℝ) ^ X.F.dist j x * X.o p K j x ≤ B1 X p K := by sorry
