-- Prove2me | Theorems.hex_c2.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_I2_zm_norm
-- name    : ReciprocityTheory.ChartRestriction.G.I2.zm_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:33:52.145826+00:00
-- url     : https://prove2.me/theorems/c23db5c5-bd64-50fa-8910-047b881cb7b2
-- title:
--   I2: zm norm
-- statement:
--   The I2 construction uses the zm norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZmNorm.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZmNorm.lean#L7-L12

import Definitions.hex_42.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_WhatContinuous
import Definitions.hex_e1.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmNorm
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
open NumberField MeasureTheory

theorem ReciprocityTheory.ChartRestriction.G.I2.zm_norm {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF}
    {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I) (hP : Ext.PackingCount)
    {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1) :
    |(Col.ob (IR I)).toBasis.det (ZM.Ib hI)| * (2 : ℝ) ^ (-(Module.finrank ℝ (IR I) : ℝ) / 2) *
      (Col.YB hI hP 1).l2 1 (ZM.zmB hI s) ≤ X.l2 1 s := by sorry
