-- Prove2me | Theorems.hex_65.hex_c5.Thm_GlobalTheory_InertiaEigenvalues_PowerSeriesFree_main
-- name    : GlobalTheory.InertiaEigenvalues.PowerSeriesFree.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:05.940709+00:00
-- url     : https://prove2.me/theorems/65c5af2c-cad0-4102-ac9a-7b5c152bdb7b
-- title:
--   Power Series Free: main
-- statement:
--   The Power Series Free construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn.lean#L48-L65

import Mathlib
import Definitions.hex_d6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.PowerSeriesFree

theorem GlobalTheory.InertiaEigenvalues.PowerSeriesFree.main : ∀ {O : Type} [CommRing O] (l : ℕ), 2 ≤ l → ∀ (φ : O⟦X⟧ →ₐ[O] O⟦X⟧), (∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) = if l ∣ m then PowerSeries.coeff (m / l) f else 0) → ∀ f : O⟦X⟧, ∃! g : Fin l → O⟦X⟧, f = ∑ j : Fin l, PowerSeries.X ^ j.val * φ (g j) := by sorry
