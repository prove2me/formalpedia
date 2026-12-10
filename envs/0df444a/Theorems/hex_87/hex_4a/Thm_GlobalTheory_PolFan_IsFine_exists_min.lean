-- Prove2me | Theorems.hex_87.hex_4a.Thm_GlobalTheory_PolFan_IsFine_exists_min
-- name    : GlobalTheory.PolFan.IsFine.exists_min
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:52:49.970689+00:00
-- url     : https://prove2.me/theorems/874a1ebf-935e-5a99-bb63-9c3072ceba74
-- title:
--   Is Fine: exists min
-- statement:
--   The Is Fine construction uses the exists min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L538-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L538-L540

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Theorems.hex_86.hex_9d.Thm_GlobalTheory_SS_Slope_exists_min
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_SS_WeakNeronEx_exists_min
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_ZH_Weights_exists_min

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
variable {X X₁ : Type} [AddCommGroup X] [AddCommGroup X₁] {m m' : ℕ}
variable {N : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.IsFine.exists_min (h : IsFine N γ) (y : X) : ∃ μ₀ : X, ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → ∀ μ,
    ∑ i, c i * (γ i (y + N • μ₀) (y + N • μ₀) : ℝ) ≤ ∑ i, c i * (γ i (y + N • μ) (y + N • μ) : ℝ) := by sorry
