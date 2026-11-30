-- Prove2me | Theorems.hex_9a.hex_cd.Thm_GlobalTheory_OneBasis_Places_det_split
-- name    : GlobalTheory.OneBasis.Places.det_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:06:43.173145+00:00
-- url     : https://prove2.me/theorems/9acd2aa4-6b64-59bb-bbc9-c9eae7207e1d
-- title:
--   Places: det split
-- statement:
--   The Places construction uses the det split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L97-L107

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

theorem GlobalTheory.OneBasis.Places.det_split {F : Type} [Field F] {r : ℕ} (B Em M : Matrix (Fin r) (Fin r) F) (p : Fin r → F) (hB : B.det ≠ 0)
    (hp : ∀ i, p i ≠ 0) :
    (Em * M).det = (∏ i, p i) * ((Matrix.of fun i j => Matrix.vecMul (Em i) B⁻¹ j / p j).det * (B * M).det) := by sorry
