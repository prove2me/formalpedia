-- Prove2me | Theorems.hex_8f.hex_ce.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:01:19.697776+00:00
-- url     : https://prove2.me/theorems/8fceaad4-cadb-58b0-91b1-f4699cfd5ae4
-- title:
--   P2 M Global Theory Companion Theory Ar Root Ht Fin Local val inv  63579a0e7ad0: P2 M Global Theory Companion Theory Ar Root Ht Fin Local val inv  63579a0e7ad0
-- statement:
--   The P2 M Global Theory Companion Theory Ar Root Ht Fin Local val inv  63579a0e7ad0 construction uses the P2 M Global Theory Companion Theory Ar Root Ht Fin Local val inv  63579a0e7ad0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordDegreeBoundCharZero.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordDegreeBoundCharZero.lean#L45-L48

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {R : Type} [CommRing R] [IsLocalRing R] {z : Sp R ⟶ X}

theorem P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0 {F : Type} [Field F] {z : Sp F ⟶ X} {a : Ω} {r : F} (hs : ValAt ξ z a r) (hr : r ≠ 0) :
    ValAt ξ z a⁻¹ r⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«RootHt».«FinLocal».«val_inv₀» := P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0
