-- Prove2me | Theorems.hex_c8.hex_70.Thm_GlobalTheory_ZH_RatModel_IsHom_exists_div_pairing
-- name    : GlobalTheory.ZH.RatModel.IsHom.exists_div_pairing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:27:35.576667+00:00
-- url     : https://prove2.me/theorems/c87031ae-ab0d-586e-91c8-fe485da154fe
-- title:
--   Is Hom: exists div pairing
-- statement:
--   The Is Hom construction uses the exists div pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L131-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsHomRangeSubset.lean#L131-L155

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

theorem GlobalTheory.ZH.RatModel.IsHom.exists_div_pairing {f : M'.Z ⟶ M.Z} (hf : M.IsHom M' φ f) (s : J → Ω') {I K : Type} [Fintype I]
    [Fintype K] {a : I → J → Ω} {b : K → J → Ω} {z : M'.Z}
    (h : Submodule.span (M.O (f z)) (Set.range a) = Submodule.span (M.O (f z)) (Set.range b)) {i : I}
    (hi : M'.Div (fun i => pairing φ s (a i)) i z) : ∃ k, M'.Div (fun k => pairing φ s (b k)) k z := by sorry
