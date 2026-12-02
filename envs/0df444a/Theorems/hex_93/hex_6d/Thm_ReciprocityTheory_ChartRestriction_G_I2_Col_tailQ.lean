-- Prove2me | Theorems.hex_93.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_tailQ
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.tailQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:28:49.172506+00:00
-- url     : https://prove2.me/theorems/936df7aa-a22f-5708-8335-151e5b7097f3
-- title:
--   Col: tail Q
-- statement:
--   The Col construction uses the tail Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L62-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L62-L147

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
variable {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.tailQ (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (a : ℝ) (ha : 0 < a)
    (hcond : (dK (IR I) : ℝ) + 1 ≤ a * P.q * b0 (E := E) P.q P.R0) :
    Summable (fun c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))} =>
        Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2)) ∧
      ∑' c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))}, Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2) ≤
        2 * 3 ^ (dK (IR I)) * Real.exp (-(a * P.q * b0 (E := E) P.q P.R0)) := by sorry
