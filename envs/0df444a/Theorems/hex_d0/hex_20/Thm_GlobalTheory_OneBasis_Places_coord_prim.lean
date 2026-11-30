-- Prove2me | Theorems.hex_d0.hex_20.Thm_GlobalTheory_OneBasis_Places_coord_prim
-- name    : GlobalTheory.OneBasis.Places.coord_prim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:17:35.664428+00:00
-- url     : https://prove2.me/theorems/d0205fda-6488-4fa2-959e-7584c72cd5b7
-- title:
--   Places: coord prim
-- statement:
--   The Places construction uses the coord prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L117-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L117-L160

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places

theorem GlobalTheory.OneBasis.Places.coord_prim {F : Type} [Field F] (O : ValuationSubring F) {r : ℕ} {B : Matrix (Fin r) (Fin r) F} {p : Fin r → F}
    {s : Set (Fin r → F)} (hB : B.det ≠ 0) (hp : ∀ i, p i ≠ 0)
    (h : ∀ a : Fin r → F, (∀ i, a i / p i ∈ O) ↔ Matrix.vecMul a B ∈ Submodule.span O s) (a : Fin r → F)
    (ha : ∀ i, a i ∈ O) (ha1 : ∃ i, O.valuation (a i) = 1) :
    ∃ e ∈ s, O.valuation (a ⬝ᵥ fun j => Matrix.vecMul e B⁻¹ j / p j) = 1 := by sorry
