-- Prove2me | Theorems.hex_d2.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_out
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:28:51.493133+00:00
-- url     : https://prove2.me/theorems/d29da81d-faaa-55f0-a4e7-3a56b3c626a7
-- title:
--   Col: u Q out
-- statement:
--   The Col construction uses the u Q out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L30-L33

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_out (c : Qc X I) : uQ X I c = uc (IR I) ((Quotient.out c : X.L) : Vsp X.dim) := by sorry
