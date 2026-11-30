-- Prove2me | Theorems.hex_a9.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_mem_of_proj_two_eq_zero
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.mem_of_proj_two_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T10:27:20.063296+00:00
-- url     : https://prove2.me/theorems/a98dd26d-323b-4c81-89c9-5b9664e9c147
-- title:
--   Col: mem of proj two eq zero
-- statement:
--   The Col construction uses the mem of proj two eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/MemOfProjTwoEqZero.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/MemOfProjTwoEqZero.lean#L135-L139

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF}
variable (hI : IsSplit P I)
include hI

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.mem_of_proj_two_eq_zero {x : Vsp X.dim} (hx : x ∈ Ip X I) (h0 : p2 (IR I) x = 0) : x ∈ I := by sorry
