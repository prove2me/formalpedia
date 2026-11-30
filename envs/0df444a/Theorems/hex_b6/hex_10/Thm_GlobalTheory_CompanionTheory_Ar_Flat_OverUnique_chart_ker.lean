-- Prove2me | Theorems.hex_b6.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OverUnique_chart_ker
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.OverUnique.chart_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:50.371133+00:00
-- url     : https://prove2.me/theorems/b6109526-4662-4fe2-a52d-fc331ae03393
-- title:
--   Over Unique: chart ker
-- statement:
--   The Over Unique construction uses the chart ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointExistsUniqueEmbedding.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointExistsUniqueEmbedding.lean#L94-L103

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_42.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar.Flat.OverUnique
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
variable {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.OverUnique.chart_ker (hz : z ∈ mcPts (mCoordIdeal y)) {c : ∀ k, ι k} (hc : ∀ k, z ⟨k, c k⟩ ≠ 0)
    (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) {G : MRing ι} (h0 : aeval (fun p => y p / y ⟨p.1, c p.1⟩) G = 0) :
    aeval (fun p => z p / z ⟨p.1, c p.1⟩) G = 0 := by sorry
