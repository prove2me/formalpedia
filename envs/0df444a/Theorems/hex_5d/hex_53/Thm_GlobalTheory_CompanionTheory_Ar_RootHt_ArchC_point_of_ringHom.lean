-- Prove2me | Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_point_of_ringHom
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.point_of_ringHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:14.52771+00:00
-- url     : https://prove2.me/theorems/5d53df2c-b7c9-5ea7-8d43-98e6d521a2ba
-- title:
--   Arch C: point of ring Hom
-- statement:
--   The Arch C construction uses the point of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointsClosureCoords.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointsClosureCoords.lean#L23-L47

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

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

theorem GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.point_of_ringHom {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {F : Type} [Field F]
    (g : Γ(X, U) →+* F) :
    ∃ h : centre (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) ∈ U, ∀ t : Γ(X, U),
      (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X)).hom
        (X.presheaf.germ U _ h t) = g t := by sorry
