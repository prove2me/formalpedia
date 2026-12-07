-- Prove2me | Theorems.hex_8f.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_MixZ_Holo_baseRingHom_toSpec__1fa3d5e05a99
-- name    : P2M_GlobalTheory_CompanionTheory_MixZ_Holo_baseRingHom_toSpec__1fa3d5e05a99
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:44.336131+00:00
-- url     : https://prove2.me/theorems/8fd6154e-0a3a-5319-bd6c-c876c5232856
-- title:
--   P2 M Global Theory Companion Theory Mix Z Holo base Ring Hom to Spec  1fa3d5e05a99: P2 M Global Theory Companion Theory Mix Z Holo base Ring Hom to Spec  1fa3d5e05a99
-- statement:
--   The P2 M Global Theory Companion Theory Mix Z Holo base Ring Hom to Spec  1fa3d5e05a99 construction uses the P2 M Global Theory Companion Theory Mix Z Holo base Ring Hom to Spec  1fa3d5e05a99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicLiftGivesHolomorphicSection.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicLiftGivesHolomorphicSection.lean#L23-L25

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Holo
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
open GlobalTheory.QCoh.Qcqs

theorem P2M_GlobalTheory_CompanionTheory_MixZ_Holo_baseRingHom_toSpec__1fa3d5e05a99 {Y : Scheme.{0}} {B : CommRingCat.{0}} (ψ : B ⟶ Γ(Y, ⊤)) :
    baseRingHom (Y.toSpecΓ ≫ Spec.map ψ) ⊤ = ψ := by sorry

alias «GlobalTheory».«CompanionTheory».«MixZ».«Holo».«baseRingHom_toSpecΓ» := P2M_GlobalTheory_CompanionTheory_MixZ_Holo_baseRingHom_toSpec__1fa3d5e05a99
