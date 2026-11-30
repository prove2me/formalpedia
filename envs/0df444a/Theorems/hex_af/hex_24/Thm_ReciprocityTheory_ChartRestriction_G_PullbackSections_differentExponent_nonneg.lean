-- Prove2me | Theorems.hex_af.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_differentExponent_nonneg
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.differentExponent_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:09.719829+00:00
-- url     : https://prove2.me/theorems/af24cc8c-0c2e-5ddd-bf7f-eabbdc8ff5f5
-- title:
--   Pullback Sections: different Exponent nonneg
-- statement:
--   The Pullback Sections construction uses the different Exponent nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/IntegralValueOfChartValues.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/IntegralValueOfChartValues.lean#L59-L65

import Definitions.hex_38.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueBoundRamified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.differentExponent_nonneg (D : D7) (p : ℕ) : 0 ≤ vdP D p := by sorry
