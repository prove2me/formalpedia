-- Prove2me | Theorems.hex_74.hex_00.Thm_GlobalTheory_T_weil_whittaker_nontrivial_galois_integral
-- name    : GlobalTheory.T.weil_whittaker_nontrivial_galois_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:05.15521+00:00
-- url     : https://prove2.me/theorems/7400e9e7-7c14-5048-bf9d-d35193fa034c
-- title:
--   T: weil whittaker nontrivial galois integral
-- statement:
--   The T construction uses the weil whittaker nontrivial galois integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerNontrivialGaloisIntegralStatement.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerNontrivialGaloisIntegralStatement.lean#L19-L20

import Mathlib
import Definitions.hex_2f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegral
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_whittaker_nontrivial_galois_integral : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl → ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (lam : ℂ) (Φ : E → ℂ) (a b cc d : F), cc ≠ 0 → ∀ t : Eˣ, GL2LocalData.rW χ σ μ lam a b cc d (fun x => Φ (x * (t : E))) 1 = lam * GL2LocalData.nsg E (-cc) * (((modulus cc : ℝ)⁻¹ : ℝ) : ℂ) * (((modulus (t : E) : ℝ)⁻¹ : ℝ) : ℂ) * (χ (a / cc) : ℂ) * gaussI χ μ Φ (d / (cc * Algebra.norm F (t : E))) ((algebraMap F E cc)⁻¹ * (t : E)⁻¹) := by sorry
