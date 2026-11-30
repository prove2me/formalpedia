-- Prove2me | Theorems.hex_d5.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoD_zero_of_dense
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD.zero_of_dense
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:09.582797+00:00
-- url     : https://prove2.me/theorems/d58e867b-c91c-4de5-a6af-763529d55490
-- title:
--   SCo D: zero of dense
-- statement:
--   The SCo D construction uses the zero of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfD.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfD.lean#L13-L20

import Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
import Definitions.hex_a1.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
noncomputable section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
  {Fr : Type*} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD.zero_of_dense {U G : Set Fr} (hU : IsOpen U) (hUG : U ⊆ closure G) {F : Fr → ℂ}
    (hF : ContinuousOn F U) (h0 : ∀ y ∈ G ∩ U, F y = 0) : ∀ y ∈ U, F y = 0 := by sorry
