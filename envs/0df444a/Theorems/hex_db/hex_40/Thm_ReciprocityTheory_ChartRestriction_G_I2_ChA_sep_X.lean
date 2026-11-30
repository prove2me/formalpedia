-- Prove2me | Theorems.hex_db.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_sep_X
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.sep_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:26:37.438571+00:00
-- url     : https://prove2.me/theorems/db403299-cabe-5cc1-9672-31ee17e997de
-- title:
--   Ch A: sep X
-- statement:
--   The Ch A construction uses the sep X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ExistsShortRealSpan.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ExistsShortRealSpan.lean#L18-L23

import Definitions.hex_bb.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_OneChar
import Definitions.hex_9a.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsShortRealSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
variable {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.sep_X (hI : IsSplit P I) : ∀ g ∈ Xg X.L I, g ≠ 0 → 1 ≤ ‖g‖ := by sorry
