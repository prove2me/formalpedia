-- Prove2me | Theorems.hex_78.hex_2b.Thm_GlobalTheory_ZH_RatModel_mem_O_of_forall_valuationRing
-- name    : GlobalTheory.ZH.RatModel.mem_O_of_forall_valuationRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:47:10.976789+00:00
-- url     : https://prove2.me/theorems/782b279c-3422-5c10-a1b5-e3944f02397e
-- title:
--   Rat Model: mem O of forall valuation Ring
-- statement:
--   The Rat Model construction uses the mem O of forall valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSpecializesIsLocalization.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSpecializesIsLocalization.lean#L105-L117

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)

theorem GlobalTheory.ZH.RatModel.mem_O_of_forall_valuationRing [IsNoetherianRing o] (hn : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z)
    (z : M.Z) (φ : Ω) (h : ∀ ξ : M.Z, ξ ⤳ z → ValuationRing (M.O ξ) → φ ∈ M.O ξ) : φ ∈ M.O z := by sorry
