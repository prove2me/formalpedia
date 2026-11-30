-- Prove2me | Theorems.hex_50.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_ringHom_of_relations
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.ringHom_of_relations
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:27.95731+00:00
-- url     : https://prove2.me/theorems/5064266f-2bfa-59ae-affd-267c0090fbe3
-- title:
--   Arch C: ring Hom of relations
-- statement:
--   The Arch C construction uses the ring Hom of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointsClosureCoords.lean#L116-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointsClosureCoords.lean#L116-L139

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB

theorem GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.ringHom_of_relations {Ω : Type} [Field Ω] {κ : Type} (r : κ → Ω) (ρ : κ → ℂ)
    (h : ∀ P : MvPolynomial κ ℤ, MvPolynomial.aeval r P = 0 → MvPolynomial.aeval ρ P = 0) :
    ∃ φ : Algebra.adjoin ℤ (Set.range r) →+* ℂ, ∀ j (hj : r j ∈ Algebra.adjoin ℤ (Set.range r)),
      φ ⟨r j, hj⟩ = ρ j := by sorry
