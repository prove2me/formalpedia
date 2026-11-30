-- Prove2me | Theorems.hex_d2.hex_6a.Thm_GlobalTheory_PhiGam_Sat_exists_lifts
-- name    : GlobalTheory.PhiGam.Sat.exists_lifts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:54.334626+00:00
-- url     : https://prove2.me/theorems/d26a579d-eb8f-5469-b56d-a8a6cf4bb075
-- title:
--   Sat: exists lifts
-- statement:
--   The Sat construction uses the exists lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaModuleSaturationTheorem.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaModuleSaturationTheorem.lean#L39-L42

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_32.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatComap
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
import Definitions.hex_1b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsMore
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Sat
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]
  {W : Type} [AddCommGroup W] [Module k⸨X⸩ W] [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧ k⸨X⸩ W]

theorem GlobalTheory.PhiGam.Sat.exists_lifts (f : W →ₗ[k⸨X⸩] V) {N : Submodule k⟦X⟧ V} (hN : N.FG) :
    ∃ (m : ℕ) (b : Fin m → V), LinearIndependent k⸨X⸩ ((LinearMap.range f).mkQ ∘ b) ∧
      ∀ y ∈ N, ∃ (a : Fin m → k⟦X⟧) (x : W), f x ∈ N ∧ y = ∑ j, a j • b j + f x := by sorry
