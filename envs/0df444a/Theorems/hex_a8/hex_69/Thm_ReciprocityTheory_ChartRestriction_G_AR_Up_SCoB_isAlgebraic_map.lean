-- Prove2me | Theorems.hex_a8.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoB_isAlgebraic_map
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB.isAlgebraic_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:44:43.837673+00:00
-- url     : https://prove2.me/theorems/a8698aa6-9496-4d54-a5d2-ffaf6788cc2b
-- title:
--   SCo B: is Algebraic map
-- statement:
--   The SCo B construction uses the is Algebraic map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfB.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfB.lean#L11-L22

import Mathlib
import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB
open MvPolynomial
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB.isAlgebraic_map {ιB : Type} {y : ιB → Ω} (hy : AlgebraicIndependent K y) [Algebra K ℂ]
    (φK : Ω →ₐ[K] ℂ) {a : Ω} (ha : IsAlgebraic (Algebra.adjoin K (Set.range y)) a) :
    IsAlgebraic (Algebra.adjoin K (Set.range (φK ∘ y))) (φK a) := by sorry
