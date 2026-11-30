-- Prove2me | Theorems.hex_7b.hex_40.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_valF_unit_ne_zero
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_unit_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:46.506317+00:00
-- url     : https://prove2.me/theorems/7b409835-7b05-5f53-84b5-f9ad26137d8c
-- title:
--   Unit Product Combination: val F unit ne zero
-- statement:
--   The Unit Product Combination construction uses the val F unit ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L23-L25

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

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_unit_ne_zero {U : M.Z.Opens} (h : (U : Set M.Z).Nonempty) (u : Γ(M.Z, U)ˣ) : valF M.pt U u.val ≠ 0 := by sorry
