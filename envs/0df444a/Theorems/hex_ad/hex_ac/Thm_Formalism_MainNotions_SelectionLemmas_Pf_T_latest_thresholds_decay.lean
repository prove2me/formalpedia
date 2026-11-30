-- Prove2me | Theorems.hex_ad.hex_ac.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_latest_thresholds_decay
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.latest_thresholds_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:59.461535+00:00
-- url     : https://prove2.me/theorems/adac8400-53e7-5dc1-8210-dea8728b5ef2
-- title:
--   T: latest thresholds decay
-- statement:
--   The T construction uses the latest thresholds decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L153-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L153-L184

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.InvariantFactorPaths
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.latest_thresholds_decay (H : HypT N n0 r K LL B od bb a La p) (P : ℕ → Bool) (v : Bool)
    (hP : ∀ i (h : 1 ≤ i ∧ i ≤ N), P i = true → LL.vec ⟨i - 1, by omega⟩ = v) (l : ℕ)
    (hl : l + 1 < ((latestList P n0).map (toL r K LL B).B).length) :
    13 ^ 2 * ((latestList P n0).map (toL r K LL B).B).getD (l + 1) 0 ≤
      5 * ((latestList P n0).map (toL r K LL B).B).getD l 0 := by sorry
