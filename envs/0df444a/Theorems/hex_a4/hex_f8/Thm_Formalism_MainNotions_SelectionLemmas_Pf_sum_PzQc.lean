-- Prove2me | Theorems.hex_a4.hex_f8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_PzQc
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_PzQc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:04.669162+00:00
-- url     : https://prove2.me/theorems/a4f81df0-15b4-4a0a-83d1-2def30351ebf
-- title:
--   Pf: sum Pz Qc
-- statement:
--   The Pf construction uses the sum Pz Qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L52-L61

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_PzQc (hX : X.Hyp p K) (j v : ℤ) (hv : v ≤ X.F.fr j (r - 1)) :
    X.Pz p K j v * X.Qc p K j = p ^ (X.F.dist (j + 1) v + X.Rj p K (j + 1)) := by sorry
