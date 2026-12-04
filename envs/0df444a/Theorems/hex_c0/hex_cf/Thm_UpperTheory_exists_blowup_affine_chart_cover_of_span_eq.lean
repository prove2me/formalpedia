-- Prove2me | Theorems.hex_c0.hex_cf.Thm_UpperTheory_exists_blowup_affine_chart_cover_of_span_eq
-- name    : UpperTheory.exists_blowup_affine_chart_cover_of_span_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:07:28.74667+00:00
-- url     : https://prove2.me/theorems/c0cfbc1a-7ddd-509a-9d46-6ee38cee7b11
-- title:
--   Upper Theory: exists blowup affine chart cover of span eq
-- statement:
--   The Upper Theory construction uses the exists blowup affine chart cover of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsBlowupAffineChartCoverOfSpanEq.lean#L200-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsBlowupAffineChartCoverOfSpanEq.lean#L200-L223

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_ef.hex_08.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalBlowupChartOfSpanEq
import Definitions.hex_bf.hex_d3.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsBlowupAffineChartCoverOfSpanEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem UpperTheory.exists_blowup_affine_chart_cover_of_span_eq :
    ∀ {Z W : Scheme.{0}} (I : Z.IdealSheafData) (π : W ⟶ Z), IsBlowupAlongIdealSheaf π I → ∀ (U : Z.affineOpens) {M : ℕ} (g : Fin (M + 1) → Γ(Z, U.1)),
        Ideal.span (Set.range g) = I.ideal U →
        ∃ (V : Fin (M + 1) → W.Opens) (le : ∀ m, V m ≤ π ⁻¹ᵁ U.1) (c : ∀ m, Fin (M + 1) → Γ(W, V m)),
          (∀ m, IsAffineOpen (V m)) ∧ iSup V = π ⁻¹ᵁ U.1 ∧
          (∀ m l, π.appLE U.1 (V m) (le m) (g l) = π.appLE U.1 (V m) (le m) (g m) * c m l) ∧
          (∀ m, c m m = 1) ∧
          (∀ m, π.appLE U.1 (V m) (le m) (g m) ∈ nonZeroDivisors Γ(W, V m)) ∧
          (∀ m, Function.Surjective (MvPolynomial.eval₂Hom (π.appLE U.1 (V m) (le m)).hom (c m))) ∧
          (∀ m l, V m ⊓ V l = W.basicOpen (c m l)) := by sorry
