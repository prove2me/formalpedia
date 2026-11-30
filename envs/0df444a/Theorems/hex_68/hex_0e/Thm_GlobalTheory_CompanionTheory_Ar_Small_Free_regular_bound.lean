-- Prove2me | Theorems.hex_68.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_regular_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Small.Free.regular_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:00:56.905886+00:00
-- url     : https://prove2.me/theorems/680e42d4-3d24-596a-ae33-9259dccb3d9e
-- title:
--   Free: regular bound
-- statement:
--   The Free construction uses the regular bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginWeightFree.lean#L133-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginWeightFree.lean#L133-L189

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Free
variable {e : ℕ} {σ : Type}

theorem GlobalTheory.CompanionTheory.Ar.Small.Free.regular_bound [Fintype σ] (S : PB.AnSys e σ) (n : σ → ℝ) (lE : S.X → ℝ) (ε CE abelian₂ : ℝ) (hε : 0 < ε)
    (ht₀ : 0 < S.t₀) (hE : ∀ y ∈ S.open', lE y ≤ -ε * rW S.L S.s y + CE) :
    ∃ C' s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∀ c : σ → ℝ, ∑ a, |c a| ≤ abelian₂ → ∀ y ∈ S.open',
      s * lE y + ∑ a, c a * S.phT a (Real.exp (-(s ^ 2)⁻¹)) y - ∑ a, (c a + s * n a) * S.ph a y ≤ C' * s := by sorry
