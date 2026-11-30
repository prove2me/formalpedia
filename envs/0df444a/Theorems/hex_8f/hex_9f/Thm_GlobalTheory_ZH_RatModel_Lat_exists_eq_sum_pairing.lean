-- Prove2me | Theorems.hex_8f.hex_9f.Thm_GlobalTheory_ZH_RatModel_Lat_exists_eq_sum_pairing
-- name    : GlobalTheory.ZH.RatModel.Lat.exists_eq_sum_pairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:47:36.968132+00:00
-- url     : https://prove2.me/theorems/8f9fcd16-7b55-5f95-92b6-30b89c557f1e
-- title:
--   Lat: exists eq sum pairing
-- statement:
--   The Lat construction uses the exists eq sum pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L157-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L157-L175

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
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
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
variable {J : Type} [Fintype J]

theorem GlobalTheory.ZH.RatModel.Lat.exists_eq_sum_pairing [DecidableEq J] (EE : M.Lat J) (s : J → Ω') {I : Type} [Fintype I]
    {a : I → J → Ω} {z : M.Z} (h : EE.E z = Submodule.span (M.O z) (Set.range a)) (j : J) :
    ∃ c : I → Ω, s j = ∑ i, φ (c i) * pairing φ s (a i) := by sorry
