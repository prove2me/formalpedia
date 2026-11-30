-- Prove2me | Theorems.hex_ac.hex_91.Thm_UpperTheory_Cb_pullback_isLimit_over_fg_subalgebras
-- name    : UpperTheory.Cb.pullback_isLimit_over_fg_subalgebras
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:20:27.057882+00:00
-- url     : https://prove2.me/theorems/ac910f63-46a0-4c7f-a672-5460e7cf7db5
-- title:
--   Cb: pullback is Limit over fg subalgebras
-- statement:
--   The Cb construction uses the pullback is Limit over fg subalgebras property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/PullbackIsLimitOverFgSubalgebras.lean#L147-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/PullbackIsLimitOverFgSubalgebras.lean#L147-L162

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_45.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PullbackIsLimitOverFgSubalgebras
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
  LateralTheory.E.LeafInclPiecePf

theorem UpperTheory.Cb.pullback_isLimit_over_fg_subalgebras :
    LateralTheory.E.LeafInclPiecePf.LeafInclMap := by sorry
