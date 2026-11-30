-- Prove2me | Theorems.hex_a5.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_T0_hintMH_prod
-- name    : ReciprocityTheory.ChartRestriction.G.T0.hintMH_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T04:47:16.259573+00:00
-- url     : https://prove2.me/theorems/a5aacf5d-dc3e-4816-8e4e-22347a807304
-- title:
--   T0: hint MH prod
-- statement:
--   The T0 construction uses the hint MH prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HintLogFinprod.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HintLogFinprod.lean#L86-L90

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_60.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ComponentFormProperties
import Definitions.hex_9a.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormPts
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_08.hex_3b.Def_ReciprocityTheory_SemistableReduction_AevalIsWeightedHomogeneous
import Definitions.hex_e7.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintIntOfBounds
import Definitions.hex_4c.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintLogFinprod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MeasureTheory ReciprocityTheory.MultiplicativeHeights

theorem ReciprocityTheory.ChartRestriction.G.T0.hintMH_prod {R ι : Type*} [CommSemiring R] {D n : ℕ} (s : Finset ι)
    (q : ι → MvPolynomial (Fin (D + 1) × Fin n) R) (m : ι → ℕ) (hq : ∀ p ∈ s, HintMH (q p)) :
    HintMH (∏ p ∈ s, q p ^ m p) := by sorry
