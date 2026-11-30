-- Prove2me | Theorems.hex_95.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_act_add_left
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.act_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:04:24.973162+00:00
-- url     : https://prove2.me/theorems/9537eeca-ae8b-5095-8ca1-c39c99d34732
-- title:
--   Ch A: act add left
-- statement:
--   The Ch A construction uses the act add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/NormProjectionSq.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/NormProjectionSq.lean#L128-L131

import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_78.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_NormProjectionSq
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

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.act_add_left {dim : (E →+* ℂ) → ℕ} (α β : 𝓞 E) (v : Vsp dim) :
    act (α + β) v = act α v + act β v := by sorry
