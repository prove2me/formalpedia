-- Prove2me | Theorems.hex_5a.hex_25.Thm_PositivityTheory_HtPt_Kftwo_fact1
-- name    : PositivityTheory.HtPt.Kftwo.fact1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:26:04.289087+00:00
-- url     : https://prove2.me/theorems/5a25ab1d-6e95-525c-b5ba-55db2b65e601
-- title:
--   Kftwo: fact1
-- statement:
--   The Kftwo construction uses the fact1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L37-L39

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

theorem PositivityTheory.HtPt.Kftwo.fact1 (hm : 0 < m) : ∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r := by sorry
