-- Prove2me | Theorems.hex_4b.hex_cf.Thm_Formalism_MainNotions_flipTwoThree_wts_w
-- name    : Formalism.MainNotions.flipTwoThree.wts_w
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:06:55.312409+00:00
-- url     : https://prove2.me/theorems/4bcff1e3-068f-5e91-9299-919e68923249
-- title:
--   flip Two Three: wts w
-- statement:
--   The flip Two Three construction uses the wts w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L322-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L322-L353

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.wts_w {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hx : 4 ≤ L.sc.x) (hX : L.sc.x ≤ L.sc.X')
    (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (∀ j, j + 1 < D.R.m → wJ D u τ j ≤ wJ D u τ (j + 1)) ∧
    (¬ IsThick D τ → ∀ j < D.R.m, (wJ D u τ j : ℝ) ≤ 2 * L.sc.b') ∧
    (IsThick D τ → ∀ j < D.R.m, L.sc.b - D.R.N D.R.m ≤ (wJ D u τ j : ℝ) ∧ (wJ D u τ j : ℝ) ≤ L.sc.b + L.etaSz + 1) := by sorry
