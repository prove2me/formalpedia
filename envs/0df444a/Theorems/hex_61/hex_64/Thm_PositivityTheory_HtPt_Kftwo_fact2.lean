-- Prove2me | Theorems.hex_61.hex_64.Thm_PositivityTheory_HtPt_Kftwo_fact2
-- name    : PositivityTheory.HtPt.Kftwo.fact2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:26:18.888628+00:00
-- url     : https://prove2.me/theorems/6164f473-1808-4767-97a2-57cfa3db1db3
-- title:
--   Kftwo: fact2
-- statement:
--   The Kftwo construction uses the fact2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L41-L65

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable (m : ℕ)
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one

theorem PositivityTheory.HtPt.Kftwo.fact2 (hp : (4 * m - 1).Prime) (r : Q1 m) : r ^ 2 ≠ -1 + 0 * r := by sorry
