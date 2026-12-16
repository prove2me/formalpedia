-- Prove2me | Theorems.hex_c0.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_QuotUnif_local_bound
-- name    : GlobalTheory.CompanionTheory.Ar.QuotUnif.local_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:27:41.616209+00:00
-- url     : https://prove2.me/theorems/c0ed6574-b045-5e1f-93f9-77cfc69e9f99
-- title:
--   Quot Unif: local bound
-- statement:
--   The Quot Unif construction uses the local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricHeightBound.lean#L101-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricHeightBound.lean#L101-L203

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_3a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalForm
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_89.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundaryStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianBoundConjugateStatement
import Definitions.hex_cd.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodPointOrConjugateStatement
import Definitions.hex_a3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteGeneratingValuesStatement
import Definitions.hex_a2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExistsStatement
import Definitions.hex_13.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieMetricBoundStatement
import Definitions.hex_64.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentHolomorphicCoverStatement
import Definitions.hex_9d.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentFiniteChartsStatement
import Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHeightBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_bb.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_local_bound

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif
open _root_.Metric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.QuotUnif.local_bound (𝔐 : HodgeCpt Y S y) (h : LieMetric 𝔐.M y) (hpq : 1 ≤ D.p + D.q) {n a : ℕ}
    (w : (Fin n → ℂ) → (Σ k, J k) → ℂ) (hw : AnalyticOnNhd ℂ w (ball 0 1))
    (hm : ∀ t ∈ ball (0 : Fin n → ℂ) 1, w t ∈ mcPts (mCoordIdeal y))
    (hi : ∀ t ∈ ball (0 : Fin n → ℂ) 1, (∀ j : Fin n, (j : ℕ) < a → t j ≠ 0) → ∀ z : Sp ℂ ⟶ 𝔐.X,
      CoordsAt 𝔐.ξ y z (w t) → 𝔐.Interior z) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ ball (0 : Fin n → ℂ) 1) :
    ∃ ε Kc : ℝ, 0 < ε ∧ 1 ≤ Kc ∧ ∀ K', Kc ≤ K' → ∀ t ∈ ball t₀ ε, ∀ z : Sp ℂ ⟶ 𝔐.X, CoordsAt 𝔐.ξ y z (w t) →
      GoodPt 𝔐 z → AbBound 𝔐.t h K' z := by sorry
