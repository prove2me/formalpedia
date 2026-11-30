-- Prove2me | Theorems.hex_c2.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_EigExt_mem_eigSp_iff__c83eb840f5ac
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_EigExt_mem_eigSp_iff__c83eb840f5ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:39.273556+00:00
-- url     : https://prove2.me/theorems/c2d5bb9b-0ab2-517f-9ead-ad4ffc6c53ba
-- title:
--   P2 M Global Theory Companion Theory Ar Eig Ext mem eig Sp iff  c83eb840f5ac: P2 M Global Theory Companion Theory Ar Eig Ext mem eig Sp iff  c83eb840f5ac
-- statement:
--   The P2 M Global Theory Companion Theory Ar Eig Ext mem eig Sp iff  c83eb840f5ac construction uses the P2 M Global Theory Companion Theory Ar Eig Ext mem eig Sp iff  c83eb840f5ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceFieldExtension.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceFieldExtension.lean#L13-L16

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_09.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantEigenProjector
import Definitions.hex_38.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceFieldExtension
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigExt

theorem P2M_GlobalTheory_CompanionTheory_Ar_EigExt_mem_eigSp_iff__c83eb840f5ac {R E O : Type} [CommRing R] [AddCommGroup E] [Module R E] [CommRing O]
    (ρ : O →+* Module.End R E) (σ : O →+* R) (v : E) :
    v ∈ eigSp ρ σ ↔ ∀ a, ρ a v = σ a • v := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«EigExt».«mem_eigSp_iff'» := P2M_GlobalTheory_CompanionTheory_Ar_EigExt_mem_eigSp_iff__c83eb840f5ac
