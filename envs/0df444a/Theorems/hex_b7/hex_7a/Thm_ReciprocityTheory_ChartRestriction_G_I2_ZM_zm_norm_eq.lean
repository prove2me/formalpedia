-- Prove2me | Theorems.hex_b7.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zm_norm_eq
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.zm_norm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:32:42.60588+00:00
-- url     : https://prove2.me/theorems/b77aa409-fe9f-5c5c-bb69-daff30080923
-- title:
--   ZM: zm norm eq
-- statement:
--   The ZM construction uses the zm norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/WhatContinuous.lean#L33-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/WhatContinuous.lean#L33-L151

import Definitions.hex_2a.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeSplit
import Definitions.hex_42.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_WhatContinuous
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

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.zm_norm_eq (hI : IsSplit P I) (hP : Ext.PackingCount) {s : (Fin 1 → Vsp X.dim) → ℂ}
    (hs : s ∈ X.Sec 1 1) :
    X.l2 1 s = |(Col.ob (IR I)).toBasis.det (Ib hI)| *
      (2 : ℝ) ^ (-(Module.finrank ℝ (IR I) : ℝ) / 2) * (YB hI hP 1).l2 1 (zmB hI s) := by sorry
