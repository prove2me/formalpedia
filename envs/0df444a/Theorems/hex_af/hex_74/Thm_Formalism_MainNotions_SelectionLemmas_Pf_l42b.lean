-- Prove2me | Theorems.hex_af.hex_74.Thm_Formalism_MainNotions_SelectionLemmas_Pf_l42b
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.l42b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:00:00.548336+00:00
-- url     : https://prove2.me/theorems/af741080-5e80-5575-8371-4ac061107e47
-- title:
--   Pf: l42b
-- statement:
--   The Pf construction uses the l42b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ReflectionMemGlevCastSucc.lean#L141-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ReflectionMemGlevCastSucc.lean#L141-L162

import Definitions.hex_a7.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnConditionsOfNumericBounds
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.l42b (hX : X.Hyp p K) (j y : ℤ) (hy : y ∈ X.F.letters j) :
    8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ (X.F.dist j y + X.Rj p K j) ≤ X.a := by sorry
