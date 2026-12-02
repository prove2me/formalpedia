-- Prove2me | Theorems.hex_54.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_norm_orthProj_add_sq
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.norm_orthProj_add_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:00.662547+00:00
-- url     : https://prove2.me/theorems/54f9ad14-01e6-50f6-9e24-a9d1123b1be6
-- title:
--   ZM: norm orth Proj add sq
-- statement:
--   The ZM construction uses the norm orth Proj add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ThetaSectionPointwiseNormSqEq.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ThetaSectionPointwiseNormSqEq.lean#L65-L71

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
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

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.norm_orthProj_add_sq (v γ : Vsp X.dim) :
    ‖p2 (IR I) v + p2 (IR I) γ‖ ^ 2 = ‖p2 (IR I) v‖ ^ 2 + 2 * (Hf (p2 (IR I) v) (p2 (IR I) γ)).re +
      ‖p2 (IR I) γ‖ ^ 2 := by sorry
