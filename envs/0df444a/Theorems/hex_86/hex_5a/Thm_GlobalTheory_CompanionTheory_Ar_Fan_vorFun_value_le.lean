-- Prove2me | Theorems.hex_86.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Fan_vorFun_value_le
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.vorFun_value_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:08:05.307608+00:00
-- url     : https://prove2.me/theorems/865aac2f-151a-5291-803a-6c322b5afd26
-- title:
--   Fan: vor Fun value le
-- statement:
--   The Fan construction uses the vor Fun value le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VorFunValueLe.lean#L12-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/VorFunValueLe.lean#L12-L63

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_d8.hex_57.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VorFunValueLe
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

theorem GlobalTheory.CompanionTheory.Ar.Fan.vorFun_value_le : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g : ℕ)
    (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (n : ℕ) (r : (Fin n → ℤ) →ₗ[ℤ] X)
    (a : (Fin n → ZMod (1 + 1)) → Fin n → ℤ), Function.Surjective r → (∀ y, redV 1 (a y) = y) →
    Covers2 (fun y => r (a y)) ∧ ∀ B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ, (∀ y, 0 ≤ B y y) →
      (2 : ℝ) ^ n * evalR (vorFun O g) B ≤ 2 ^ g * ∑ y, B (r (a y)) (r (a y)) ∧
      ((2 : ℝ) ^ n * evalR (vorFun O g) B = 2 ^ g * ∑ y, B (r (a y)) (r (a y)) ↔ ∀ y, IsMin2 B (r (a y))) := by sorry
