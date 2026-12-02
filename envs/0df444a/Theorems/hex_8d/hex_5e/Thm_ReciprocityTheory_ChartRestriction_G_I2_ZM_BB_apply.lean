-- Prove2me | Theorems.hex_8d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_BB_apply
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.BB_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:21:18.393407+00:00
-- url     : https://prove2.me/theorems/8d5e86a2-e92b-54e3-8d05-c41080757b9b
-- title:
--   ZM: BB apply
-- statement:
--   The ZM construction uses the BB apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TopLeSpanBf.lean#L139-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TopLeSpanBf.lean#L139-L139

import Definitions.hex_cf.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
import Definitions.hex_de.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TopLeSpanBf
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.BB_apply (hI : IsSplit P I) (hP : Ext.PackingCount) (k) : BB hI hP k = Bf hI hP k := by sorry
