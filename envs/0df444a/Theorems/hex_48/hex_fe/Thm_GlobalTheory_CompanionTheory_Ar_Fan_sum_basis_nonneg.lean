-- Prove2me | Theorems.hex_48.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Fan_sum_basis_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.sum_basis_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:57.648015+00:00
-- url     : https://prove2.me/theorems/48fe753d-2a50-5aa3-b1ed-f4e198c124c8
-- title:
--   Fan: sum basis nonneg
-- statement:
--   The Fan construction uses the sum basis nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PsdConeAddMem.lean#L24-L28

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b4.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {X₁ X₂ : Type} [AddCommGroup X₁] [AddCommGroup X₂]

theorem GlobalTheory.CompanionTheory.Ar.Fan.sum_basis_nonneg {K : Type} [Fintype K] (e : Module.Basis K ℤ X₁) {B : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} (h : IsPosDef B)
    (c : K → ℝ) : 0 ≤ ∑ k, ∑ l, c k * c l * B (e k) (e l) := by sorry
