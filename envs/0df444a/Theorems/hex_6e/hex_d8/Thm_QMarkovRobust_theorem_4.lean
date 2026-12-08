-- Prove2me | Theorems.hex_6e.hex_d8.Thm_QMarkovRobust_theorem_4
-- name    : QMarkovRobust.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:09.012068+00:00
-- url     : https://prove2.me/theorems/6ed8f72a-8ff9-5a60-8161-6df48e2db252
-- title:
--   Theorem 4 — $\Delta(\rho)\ge I(A:C|B)_\rho$
-- statement:
--   For every state $\rho_{ABC}$ of finite-dimensional systems $A,B,C$,
--   $$\Delta(\rho)\ge I(A:C|B)_\rho,$$
--   where $\Delta(\rho)=\inf D(\rho\|\mu)$ over the quantum Markov states $\mu$ on all finite-dimensional extensions $\hat A\hat B\hat C\supseteq ABC$ (Eq. (25)). Both sides are in bits.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: D(ρ‖σ) = Tr ρ(log ρ − log σ), +∞ when supp ρ ⊄ supp σ (p. 2) → relEnt ρ σ : EReal, equal to ⊤ unless ker σ ⊆ ker ρ, otherwise Re Tr ρ(log₂ ρ − log₂ σ); reason: EReal represents +∞; ker σ ⊆ ker ρ is supp ρ ⊆ supp σ for Hermitian operators
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Theorem 4, p. 9

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Theorem 4 (PDF p. 9), Eq. (51). For every
state `ρ_ABC` of finite-dimensional systems, the relative entropy distance to the quantum Markov
states (over all finite-dimensional extensions, Eq. (25)) is at least the conditional mutual
information: `Δ(ρ) ≥ I(A:C|B)_ρ` (bits). -/
theorem theorem_4 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ((cmi ρ : ℝ) : EReal) ≤ Delta ρ := by sorry

end QMarkovRobust
