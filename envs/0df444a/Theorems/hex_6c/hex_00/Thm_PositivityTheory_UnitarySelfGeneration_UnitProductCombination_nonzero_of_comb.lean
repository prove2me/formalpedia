-- Prove2me | Theorems.hex_6c.hex_00.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_nonzero_of_comb
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.nonzero_of_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:46.54232+00:00
-- url     : https://prove2.me/theorems/6c003e8c-9a36-5145-b221-b80dd4bd2291
-- title:
--   Unit Product Combination: nonzero of comb
-- statement:
--   The Unit Product Combination construction uses the nonzero of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L91-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L91-L110

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.nonzero_of_comb {e : H.ι → Ω} {J : Type} {s : J → H.Sec} {t : J → Ω} (hv : ∀ k, M.HasVal e (s k) (t k))
    (hs : ⨆ k, nonzeroLocus (s k) = ⊤) {n : ℕ} (γ : Fin n → J)
    (hc : ∀ j, ∃ a : Fin n → o, t j = ∑ k, algebraMap o Ω (a k) * t (γ k)) :
    ⨆ k, nonzeroLocus (s (γ k)) = ⊤ := by sorry
