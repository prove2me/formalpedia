-- Prove2me | Theorems.hex_79.hex_72.Thm_GlobalTheory_OneBasis_Places_exists_det_unit
-- name    : GlobalTheory.OneBasis.Places.exists_det_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:06:41.342764+00:00
-- url     : https://prove2.me/theorems/7972848d-a31f-5237-baaa-c386942d12fe
-- title:
--   Places: exists det unit
-- statement:
--   The Places construction uses the exists det unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L74-L95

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

theorem GlobalTheory.OneBasis.Places.exists_det_unit {F J : Type} [Field F] (O : ValuationSubring F) {r : ℕ} (v : J → Fin r → F)
    (hv : ∀ i j, v i j ∈ O)
    (h : ∀ a : Fin r → F, (∀ i, a i ∈ O) → (∃ i, O.valuation (a i) = 1) → ∃ i, O.valuation (a ⬝ᵥ v i) = 1) :
    ∃ f : Fin r → J, O.valuation (Matrix.of fun i j => v (f i) j).det = 1 := by sorry
