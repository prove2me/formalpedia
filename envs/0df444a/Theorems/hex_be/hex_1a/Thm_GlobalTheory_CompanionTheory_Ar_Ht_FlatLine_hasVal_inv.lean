-- Prove2me | Theorems.hex_be.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Ht_FlatLine_hasVal_inv
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.FlatLine.hasVal_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:48.186005+00:00
-- url     : https://prove2.me/theorems/be1a346e-efa1-5a5a-8ef0-197d484fc1e8
-- title:
--   Flat Line: has Val inv
-- statement:
--   The Flat Line construction uses the has Val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineHeightBoundedUnit.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineHeightBoundedUnit.lean#L14-L27

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_7f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompareStatement
import Definitions.hex_f6.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.FlatLine
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Ht.FlatLine.hasVal_inv {y : (Σ k, ι k) → Ω} {a : K → ℤ} {u : Ω} (hu : u ≠ 0) {𝕜 : Type} [Field 𝕜]
    {z : (Σ k, ι k) → 𝕜} (hz : z ∈ ptsOver 𝕜 (mCoordIdeal y)) {val : 𝕜} (hv : val ≠ 0)
    (h : HasVal y a u z val) : HasVal y (-a) u⁻¹ z val⁻¹ := by sorry
