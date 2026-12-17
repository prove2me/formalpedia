-- Prove2me | Theorems.hex_4e.hex_f3.Thm_DeFinettiAnyDist_lemma_3
-- name    : DeFinettiAnyDist.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:23.35006+00:00
-- url     : https://prove2.me/theorems/4ef317f0-49ca-5100-a74c-b345fda4999c
-- title:
--   Lemma 3 — single-copy Choi completion with cost $c_\rho=1/(d_A\|\rho_A\|_\infty)$
-- statement:
--   **Lemma 3 (Single-copy Choi-completion).** Let $\rho_{AB}$ be a bipartite state with reduced state $\rho_A$ (finite-dimensional, nonzero $A$ and $B$), and define $c_\rho:=1/(d_A\|\rho_A\|_\infty)$. Then $d_A^{-1}\le c_\rho\le1$, and
--   $$\hat\rho_{AB}:=c_\rho\rho_{AB}+(\tau_A-c_\rho\rho_A)\otimes\tau_B$$
--   is a Choi state, i.e. a state with $\hat\rho_A=\tau_A$, satisfying $\hat\rho_{AB}\ge c_\rho\rho_{AB}\ge0$.
--
--   Differences from the source:
--   - encoding: ‖ρ_A‖_∞ → the published Schatten norm at p = ⊤ (operator norm); reason: same quantity
--   - encoding: finite-dimensional systems A, B → nonempty finite index types; reason: standing assumption (p. 10, p. 19)
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 3, p. 22

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 3** (Single-copy Choi-completion; arXiv:2609.40343v1, Lemma 3, p. 22). Let `ρ_{AB}` be
a bipartite state with reduced state `ρ_A = Tr_B ρ_{AB}`, and `c_ρ := 1/(d_A ‖ρ_A‖_∞)`
(`‖·‖_∞` the operator norm). Then `d_A^{-1} ≤ c_ρ ≤ 1`, and
`ρ̂_{AB} := c_ρ ρ_{AB} + (τ_A - c_ρ ρ_A) ⊗ τ_B` is a Choi state (a state with `ρ̂_A = τ_A`)
satisfying `ρ̂_{AB} ≥ c_ρ ρ_{AB} ≥ 0`. -/
theorem lemma_3 {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsState ρ) :
    (Fintype.card A : ℝ)⁻¹ ≤ choiCost ρ ∧ choiCost ρ ≤ 1 ∧
      IsState (choiCompletion ρ) ∧ ptraceR (choiCompletion ρ) = tau A ∧
      (choiCompletion ρ - ((choiCost ρ : ℝ) : ℂ) • ρ).PosSemidef ∧
      (((choiCost ρ : ℝ) : ℂ) • ρ).PosSemidef := by sorry

end DeFinettiAnyDist
