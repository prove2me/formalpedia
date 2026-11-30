-- Prove2me | Theorems.hex_a6.hex_09.Thm_PositivityTheory_HtPt_Cg_left_inv_of_residue
-- name    : PositivityTheory.HtPt.Cg.left_inv_of_residue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:24:40.647306+00:00
-- url     : https://prove2.me/theorems/a60947e4-b407-43ab-97fe-ab7f177a6c5f
-- title:
--   Cg: left inv of residue
-- statement:
--   The Cg construction uses the left inv of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CgSplit.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CgSplit.lean#L7-L27

import Mathlib
import Definitions.hex_fb.hex_0a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CgSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open Matrix

theorem PositivityTheory.HtPt.Cg.left_inv_of_residue {A : Type} [CommRing A] [IsLocalRing A] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n A)
    (h : ∀ u, (M.map (IsLocalRing.residue A)).mulVec u = 0 → u = 0) : ∃ N : Matrix n m A, N * M = 1 := by sorry
