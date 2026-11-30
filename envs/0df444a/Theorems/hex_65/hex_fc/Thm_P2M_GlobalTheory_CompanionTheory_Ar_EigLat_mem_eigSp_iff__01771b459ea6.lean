-- Prove2me | Theorems.hex_65.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Ar_EigLat_mem_eigSp_iff__01771b459ea6
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_EigLat_mem_eigSp_iff__01771b459ea6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:10.690709+00:00
-- url     : https://prove2.me/theorems/65fc18c3-06f7-519c-afc8-656f3abac215
-- title:
--   P2 M Global Theory Companion Theory Ar Eig Lat mem eig Sp iff  01771b459ea6: P2 M Global Theory Companion Theory Ar Eig Lat mem eig Sp iff  01771b459ea6
-- statement:
--   The P2 M Global Theory Companion Theory Ar Eig Lat mem eig Sp iff  01771b459ea6 construction uses the P2 M Global Theory Companion Theory Ar Eig Lat mem eig Sp iff  01771b459ea6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenFieldExtension.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenFieldExtension.lean#L13-L15

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_09.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantEigenProjector
import Definitions.hex_40.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenFieldExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat

theorem P2M_GlobalTheory_CompanionTheory_Ar_EigLat_mem_eigSp_iff__01771b459ea6 {k W O : Type} [Field k] [AddCommGroup W] [Module k W] [CommRing O]
    {ρ : O →+* Module.End k W} {τ : O →+* k} {x : W} : x ∈ eigSp ρ τ ↔ ∀ a, ρ a x = τ a • x := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«EigLat».«mem_eigSp_iff'» := P2M_GlobalTheory_CompanionTheory_Ar_EigLat_mem_eigSp_iff__01771b459ea6
