-- Prove2me | Theorems.hex_ac.hex_83.Thm_GlobalTheory_CM_PureTriple_exists_isHomFamily
-- name    : GlobalTheory.CM.PureTriple.exists_isHomFamily
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:30.750292+00:00
-- url     : https://prove2.me/theorems/ac83b10b-4aa5-5dbd-82bb-0d76ee043453
-- title:
--   Pure Triple: exists is Hom Family
-- statement:
--   The Pure Triple construction uses the exists is Hom Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsHomFamilyOfPureTypeComplexTriple.lean#L106-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsHomFamilyOfPureTypeComplexTriple.lean#L106-L172

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PureTriple
open GlobalTheory.PointUnif GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.PureTriple.exists_isHomFamily (T : PAT H (Sp ℂ)) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (u : HolUnif T.pol.A T.pol.L T.pol.g) {Hm : Matrix (Fin T.pol.g) (Fin T.pol.g) ℂ} {χ : u.Λ → ℂ}
    (hAH : u.IsAH Hm χ) (hD : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v)
    (hθ : ∀ (k : ℕ) s, ∃! θ, u.IsThetaFn Hm χ k θ ∧ u.IsFnPow k s θ)
    {D : Datum H} {Pe : D.La →+ (Fin g → ℂ)} (F : (Fin g → ℂ) ≃ₗ[ℂ] (Fin T.pol.g → ℂ)) (hP : IsPeriod D ty Pe)
    (hF : ∀ z, F z ∈ u.Λ ↔ z ∈ Pe.range) (hE : ∀ a b, (hermForm Hm (F (Pe a)) (F (Pe b))).im = D.EF a b)
    (hact : ∀ (s : 𝓞 E) z, u.ex (F fun k => ty k (s : E) * z k) = u.ex (F z) ≫ T.t.act.act s)
    {PC : Out.PolAV (Sp ℂ)} (u₀ : HolUnif PC.A PC.L PC.g) {c : ℂ}
    (hg : PC.g = 1) (hu : IsThetaUnif u₀) (hc : c ≠ 0) (hΛ : IsQuadLattice u₀.Λ H.d c) {ρ : ℂ}
    (hρ : ρ ^ 2 = -(H.d : ℂ)) (L : Submodule (𝓞 E) D.La) (hLρ : ∀ a : L, (a : D.La) ∈ lat hP ρ) :
    ∃ φ : L → (PC.A ⟶ T.t.G), (∀ v, IsTangent v → IsHomFamily T.t PC.A PC.L v L ρ Set.univ φ) ∧
      ∀ a z, (u₀.ex fun _ => c * z) ≫ φ a = u.ex (F (z • Pe a)) := by sorry
