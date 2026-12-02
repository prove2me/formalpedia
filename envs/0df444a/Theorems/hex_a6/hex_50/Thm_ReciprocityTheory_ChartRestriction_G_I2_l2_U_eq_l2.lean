-- Prove2me | Theorems.hex_a6.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_I2_l2_U_eq_l2
-- name    : ReciprocityTheory.ChartRestriction.G.I2.l2_U_eq_l2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:00.575548+00:00
-- url     : https://prove2.me/theorems/a6500ce1-cc70-52c1-9d53-7c5ef265a28d
-- title:
--   I2: l2 U eq l2
-- statement:
--   The I2 construction uses the l2 U eq l2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColTorusD.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColTorusD.lean#L130-L138

import Definitions.hex_1c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusA
import Definitions.hex_1b.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusB
import Definitions.hex_fb.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusC
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
import Definitions.hex_94.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_MemSpanBn
import Definitions.hex_83.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusD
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
open NumberField Complex MeasureTheory
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.l2_U_eq_l2 {q : ℕ} {F : (Fin 1 → Vsp X.dim) → ℂ} (hF : F ∈ X.Sec q 1) (a : Fin 1 → Vsp X.dim) :
    X.l2 q (X.U q a F) = X.l2 q F := by sorry
