-- Prove2me | Theorems.hex_a2.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_norm_le_of_small
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.Mult.norm_le_of_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:39.050479+00:00
-- url     : https://prove2.me/theorems/a20680e7-479d-598a-a89b-5d961a269717
-- title:
--   Mult: norm le of small
-- statement:
--   The Mult construction uses the norm le of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L38-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StrictWeightGrowthBound.lean#L38-L73

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_ac.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValueStatement
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Mult
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Plug.Mult.norm_le_of_small (y : (Σ k, ι k) → Ω) (A : HermLine ι) (a₀ D : K → ℤ) (ε σ : Ω) (τ N : ℕ)
    (hD : ∀ k, D k = τ * A.a k + N * a₀ k) (hS : IsSmallH (mCoordIdeal y) y A τ σ)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) {x W : ℂ}
    (hx : Small.HasVal y a₀ ε z x) (hW : Small.HasVal y D (σ * ε ^ N) z W) :
    ‖W‖ ≤ ‖x‖ ^ N * A.h z ^ τ := by sorry
