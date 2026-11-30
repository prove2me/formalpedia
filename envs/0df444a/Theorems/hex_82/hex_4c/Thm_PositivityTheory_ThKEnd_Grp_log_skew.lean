-- Prove2me | Theorems.hex_82.hex_4c.Thm_PositivityTheory_ThKEnd_Grp_log_skew
-- name    : PositivityTheory.ThKEnd.Grp.log_skew
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:27.394301+00:00
-- url     : https://prove2.me/theorems/824c2e6e-4aa1-50cd-b847-09a013d47664
-- title:
--   Grp: log skew
-- statement:
--   The Grp construction uses the log skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L157-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L157-L185

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}

theorem PositivityTheory.ThKEnd.Grp.log_skew {x : Matrix n n R} (h : x * x * x = 0) (hu : (1 + x)ᵀ * J * (1 + x).map c = J) :
    (x - (⅟2 : A) • (x * x))ᵀ * J + J * (x - (⅟2 : A) • (x * x)).map c = 0 := by sorry
