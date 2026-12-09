-- Prove2me | Theorems.hex_81.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptHodge_finrank_eig
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CptHodge.finrank_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:17:50.114522+00:00
-- url     : https://prove2.me/theorems/8184d1ae-a759-5ebe-9836-25f2c7624932
-- title:
--   Cpt Hodge: finrank eig
-- statement:
--   The Cpt Hodge construction uses the finrank eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLinePAdicBound.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLinePAdicBound.lean#L91-L106

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_4f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModel
import Definitions.hex_4a.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeDvrDegreeStatement
import Definitions.hex_ba.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeLatticeGermSystemStatement
import Definitions.hex_a4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGermSystemStatement
import Definitions.hex_d1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureCharacterStatement
import Definitions.hex_6f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermSystemHeightFreeStatement
import Definitions.hex_3c.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeTransportEquivStatement
import Definitions.hex_fc.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFreeStatement
import Definitions.hex_6c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGenericStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_60.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptHodge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Ω : Type} [Field Ω] {W V : Type} [AddCommGroup W] [Module Ω W] [AddCommGroup V] [Module Ω V]

theorem GlobalTheory.CompanionTheory.Ar.Flat.CptHodge.finrank_eig (e : W ≃ₗ[Ω] V) (ρ' : 𝓞 E →+* Module.End Ω W) (ρ : 𝓞 E →+* Module.End Ω V)
    (h : ∀ a v, e (ρ' a v) = ρ a (e v)) (s : E →+* Ω) (χ : 𝓞 E →+* Ω) (hχ : ∀ a : 𝓞 E, χ a = s (a : E)) :
    Module.finrank Ω (HT.eigSp ρ' s) = Module.finrank Ω (eigSp ρ χ) := by sorry
