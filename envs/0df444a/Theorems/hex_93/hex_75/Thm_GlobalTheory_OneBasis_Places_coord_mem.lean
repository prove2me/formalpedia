-- Prove2me | Theorems.hex_93.hex_75.Thm_GlobalTheory_OneBasis_Places_coord_mem
-- name    : GlobalTheory.OneBasis.Places.coord_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:20:33.661503+00:00
-- url     : https://prove2.me/theorems/9375e87b-7f45-54d1-a722-ad0588563668
-- title:
--   Places: coord mem
-- statement:
--   The Places construction uses the coord mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L109-L115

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

theorem GlobalTheory.OneBasis.Places.coord_mem {F : Type} [Field F] (O : ValuationSubring F) {r : ℕ} {B : Matrix (Fin r) (Fin r) F} {p : Fin r → F}
    {s : Set (Fin r → F)} (hB : B.det ≠ 0)
    (h : ∀ a : Fin r → F, (∀ i, a i / p i ∈ O) ↔ Matrix.vecMul a B ∈ Submodule.span O s) {e : Fin r → F} (he : e ∈ s)
    (j : Fin r) : Matrix.vecMul e B⁻¹ j / p j ∈ O := by sorry
