-- Prove2me | Theorems.hex_98.hex_15.Thm_GlobalTheory_PointMap_mapV_mem_latTSub
-- name    : GlobalTheory.PointMap.mapV_mem_latTSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:29:48.605077+00:00
-- url     : https://prove2.me/theorems/98159811-cf88-5fbb-b6d9-33fa12af8386
-- title:
--   Point Map: map V mem lat TSub
-- statement:
--   The Point Map construction uses the map V mem lat TSub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodPointDimOne.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodPointDimOne.lean#L53-L55

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.TorusTateLie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointMap
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] {P P' : Point p v O Λ}
  (α : P.A.A ⟶ P'.A.A) [IsMonHom α]
variable [Algebra ℤ_[p] C]
variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]

theorem GlobalTheory.PointMap.mapV_mem_latTSub (h : ∀ a, P.oA.act a ≫ α = α ≫ P'.oA.act a) (τ : Λ →+* O) {x : P.V}
    (hx : x ∈ P.latTSub τ) : mapV P P' α x ∈ P'.latTSub τ := by sorry
