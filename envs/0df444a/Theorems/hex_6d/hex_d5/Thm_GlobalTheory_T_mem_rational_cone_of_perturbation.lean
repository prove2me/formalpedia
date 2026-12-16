-- Prove2me | Theorems.hex_6d.hex_d5.Thm_GlobalTheory_T_mem_rational_cone_of_perturbation
-- name    : GlobalTheory.T.mem_rational_cone_of_perturbation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:53:11.169527+00:00
-- url     : https://prove2.me/theorems/6dd5de65-9dc5-504e-b3f7-488013f94b56
-- title:
--   T: mem rational cone of perturbation
-- statement:
--   The T construction uses the mem rational cone of perturbation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemRationalConeOfPerturbationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemRationalConeOfPerturbationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ab.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemRationalConeOfPerturbation
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_61.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemRationalConeOfPerturbationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_rational_cone_of_perturbation : ∀ (X : Type) [AddCommGroup X] [Module.Finite ℤ X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (B B₀ : X →ₗ[ℤ] X →ₗ[ℤ] ℝ), (∀ ε : ℝ, 0 < ε → B + ε • B₀ ∈ rcone γ) → B ∈ rcone γ := by sorry
