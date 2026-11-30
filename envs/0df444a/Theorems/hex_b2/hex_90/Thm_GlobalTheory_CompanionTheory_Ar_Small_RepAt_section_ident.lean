-- Prove2me | Theorems.hex_b2.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_section_ident
-- name    : GlobalTheory.CompanionTheory.Ar.Small.RepAt.section_ident
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:30:20.21686+00:00
-- url     : https://prove2.me/theorems/b290fb6a-9bb0-5381-835f-02fba33ad753
-- title:
--   Rep At: section ident
-- statement:
--   The Rep At construction uses the section ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L257-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L257-L277

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_50.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentres
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_fe.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordField
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Definitions.hex_e1.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.RepAt

theorem GlobalTheory.CompanionTheory.Ar.Small.RepAt.section_ident {K R F : Type} [Fintype K] [Fintype R] [Field F] (Y : K → F) (hY : ∀ k, Y k ≠ 0)
    (x : R → K → ℤ) (A : K → ℤ) (e : R → F) (n : R → ℤ) (q : ℕ) (k₀ : K)
    (hA : A k₀ = 1 ∧ ∀ k, k ≠ k₀ → A k = 0) (a : K → ℤ)
    (ha : ∀ k, a k = -(q : ℤ) * A k + ∑ r, -n r * x r k) (B : F) :
    B * (∏ r, e r ^ n r) * ∏ k, Y k ^ (-a k) = B * Y k₀ ^ q / ∏ r, ((∏ k, Y k ^ x r k) * e r) ^ (-n r) := by sorry
