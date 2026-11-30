-- Prove2me | Theorems.hex_d8.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_T0_wa_exists_coe
-- name    : ReciprocityTheory.ChartRestriction.G.T0.wa_exists_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T01:18:46.309948+00:00
-- url     : https://prove2.me/theorems/d8b1455f-aaee-4486-b74e-a33c3cb23e9e
-- title:
--   T0: wa exists coe
-- statement:
--   The T0 construction uses the wa exists coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/WeakApprox.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/WeakApprox.lean#L11-L14

import Mathlib
import Definitions.hex_60.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_WeakApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open Filter
variable {F : Type*} [Field F]

theorem ReciprocityTheory.ChartRestriction.G.T0.wa_exists_coe (w : AddValuation F (WithTop ℤ)) (hw : ∀ a : F, a ≠ 0 → w a ≠ ⊤) {a : F}
    (ha : a ≠ 0) : ∃ m : ℤ, w a = m := by sorry
