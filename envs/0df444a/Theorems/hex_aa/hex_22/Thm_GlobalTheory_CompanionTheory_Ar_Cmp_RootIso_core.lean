-- Prove2me | Theorems.hex_aa.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_core
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:58.530658+00:00
-- url     : https://prove2.me/theorems/aa224dad-9b89-565a-a418-b5534e05cff5
-- title:
--   Root Iso: core
-- statement:
--   The Root Iso construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptIsoCompare.lean#L294-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptIsoCompare.lean#L294-L386

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_8e.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.core (e : X' ≅ X) {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
    (hξ : ξ' ≫ e.hom = ξ) {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {Li Li' : Type} [AddCommGroup Li]
    [Module Ω Li] [AddCommGroup Li'] [Module Ω Li'] (M : LieModel G ξ Li) (M' : LieModel G' ξ' Li')
    (Lb : LB G.left) (Lb' : LB G'.left) (φ : Li ≃ₗ[Ω] Li') (V : Lat ξ Li) (V' : Lat ξ' Li') {r : ℕ}
    (b b' : Fin r → _) (j : Fin r) (n : ℤ) (hb' : LinearIndependent Ω b')
    (hfl' : V'.IsFlagVBOn Set.univ b')
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (L L' : HermLine ι)
    (e₀ e₀' : Ω) (Int : (Spec (CommRingCat.of ℂ) ⟶ X) → Prop) (Int' : (Spec (CommRingCat.of ℂ) ⟶ X') → Prop)
    (tie : CoordTie ℤ ξ fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) (hB : Birational y)
    (hV : ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) (v : Li), v ∈ V ⟨e.hom q.1, h⟩ ↔ φ v ∈ V' q)
    (hF : ∀ k : ℕ, (flagStep Ω b k).map (φ : Li →ₗ[Ω] Li') = flagStep Ω b' k)
    (hI : ∀ z : Spec (CommRingCat.of ℂ) ⟶ X', (Int' z ↔ Int (z ≫ e.hom)) ∧ (Int' z →
      ∀ (b : Fin r → Li) (Γ : Matrix (Fin r) (Fin r) ℂ),
        M.GramAt Lb (z ≫ e.hom) b Γ ↔ M'.GramAt Lb' z (fun i => φ (b i)) Γ))
    (hD : (Lat.tens (fun _ : Unit => V.gr b j) fun _ => n).IsDegOn Set.univ y L.a e₀)
    (hD' : (Lat.tens (fun _ : Unit => V'.gr b' j) fun _ => n).IsDegOn Set.univ y L'.a e₀')
    (hH : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, ι k) → ℂ), CoordsAt ξ y z w → Int z →
      ∀ t ν, M.IsGrNorm Lb V b j z t ν → SecNorm ξ y L e₀ z w (t ^ n) (ν ^ n))
    (hH' : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X') (w : (Σ k, ι k) → ℂ), CoordsAt ξ' y z w → Int' z →
      ∀ t ν, M'.IsGrNorm Lb' V' b' j z t ν → SecNorm ξ' y L' e₀' z w (t ^ n) (ν ^ n))
    (hG : ∀ z : Spec (CommRingCat.of ℂ) ⟶ X, Int z → ∃ (h : genPt ξ ⤳ centre z) (c : Fin r → Li)
      (Γ : Matrix (Fin r) (Fin r) ℂ), (∀ k, flagStep Ω c k = flagStep Ω b k) ∧ V.IsFrameAt c ⟨centre z, h⟩ ∧
        M.GramAt Lb z c Γ ∧ Γ.PosDef) :
    IsoLineOn (mCoordIdeal y) {w | ∃ z : Spec (CommRingCat.of ℂ) ⟶ X, CoordsAt ξ y z w ∧ Int z} L L' := by sorry
