-- Prove2me | Theorems.hex_96.hex_fd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_step_sq_8d0924e1fd69
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_step_sq_8d0924e1fd69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:05.216701+00:00
-- url     : https://prove2.me/theorems/96fd405a-d4b0-5626-adec-d7d2cdf3eac0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson step sq 8d0924e1fd69: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson step sq 8d0924e1fd69
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson step sq 8d0924e1fd69 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson step sq 8d0924e1fd69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L146-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L146-L199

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_step_sq_8d0924e1fd69 (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖)
    (V : Submodule ℂ M) (hV : ∀ u ∈ V, (∑ i, X i * X i) u ∈ V)
    (k : ℕ) (A B γ s : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hγ0 : 0 ≤ γ)
    (hγ : ∀ j, ∑ i, ∑ m, 2 * ‖c i j m‖ ≤ γ)
    (hΔ : ∀ u ∈ V, ‖(∑ i, X i * X i) u‖ ≤ s ^ 2 * ‖u‖)
    (hA : ∀ l : List (Fin d), l.length = k → ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ A * ‖u‖)
    (hB : ∀ l : List (Fin d), l.length = k + 1 → ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ B * ‖u‖)
    (l : List (Fin d)) (hl : l.length = k) (i : Fin d) (u : M) (hu : u ∈ V) :
    ‖X i ((l.map X).prod u)‖ ^ 2 ≤
      (s ^ 2 * A ^ 2 + (k * γ + a * d) * A * B) * ‖u‖ ^ 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«step_sq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_step_sq_8d0924e1fd69
