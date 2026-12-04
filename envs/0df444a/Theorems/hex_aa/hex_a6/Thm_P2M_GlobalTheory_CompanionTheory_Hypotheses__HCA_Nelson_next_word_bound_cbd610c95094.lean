-- Prove2me | Theorems.hex_aa.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_next_word_bound_cbd610c95094
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_next_word_bound_cbd610c95094
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:03:26.356573+00:00
-- url     : https://prove2.me/theorems/aaa6107b-2fb2-556c-9719-4a8362e1f023
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson next word bound cbd610c95094: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson next word bound cbd610c95094
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson next word bound cbd610c95094 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson next word bound cbd610c95094 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L211-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L211-L245

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_next_word_bound_cbd610c95094 (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖)
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (hV : ∀ u ∈ V, (∑ i, X i * X i) u ∈ V)
    (k : ℕ) (A γ s : ℝ) (hA0 : 0 ≤ A) (hs0 : 0 ≤ s) (hγ0 : 0 ≤ γ)
    (hγ : ∀ j, ∑ i, ∑ m, 2 * ‖c i j m‖ ≤ γ)
    (hΔ : ∀ u ∈ V, ‖(∑ i, X i * X i) u‖ ≤ s ^ 2 * ‖u‖)
    (hA : ∀ l : List (Fin d), l.length = k → ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ A * ‖u‖) :
    ∀ l : List (Fin d), l.length = k + 1 → ∀ u ∈ V,
      ‖(l.map X).prod u‖ ≤ (s + (k * γ + a * d)) * A * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«next_word_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_next_word_bound_cbd610c95094
