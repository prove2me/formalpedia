-- Prove2me | Theorems.hex_68.hex_9e.Thm_ProductStateApprox_lemma_18_3
-- name    : ProductStateApprox.lemma_18_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:14.749178+00:00
-- url     : https://prove2.me/theorems/689e80af-d0ae-5b8d-aa30-a2d134844714
-- title:
--   Lemma 18, part 3 (Monotonicity under Local Operations) — local channels do not increase $I(Q_1:\dots:Q_k|R)$
-- statement:
--   Let $\sum_tp_t\rho_t\otimes|t\rangle\langle t|_R$ be a quantum-classical state on $Q_1\dots Q_kR$ and let $\Lambda_v$ be a quantum channel from $Q_v$ to $Q'_v$ for each site (Kraus operators, arbitrary output spaces). With $\pi_t=(\Lambda_1\otimes\dots\otimes\Lambda_k)(\rho_t)$,
--   $$I(Q_1:\dots:Q_k|R)_\pi\le I(Q_1:\dots:Q_k|R)_\rho .$$
--   The printed statement is the case $\pi=\Lambda^{Q_1}\otimes\mathrm{id}^{Q_2\dots Q_k}(\rho)$.
--
--   Differences from the source:
--   - generalization: π = Λ^{Q1} ⊗ id^{Q2…Qk}(ρ), one channel on Q1 → π_t = (Λ_1 ⊗ ⋯ ⊗ Λ_k)(ρ_t), one channel Λ_v (Kraus operators, any output space Q′_v) on every site; reason: taking Λ_v = id for v ≠ 1 gives the printed statement
--   - reading: ρ^{Q1…QkR} → R a classical register (quantum-classical state with probability vector p and states ρ_t); reason: (24) defines I(Q1:…:Qk|R) only for quantum-classical states
--   - encoding: Λ^{Q1} any quantum operation → channels given by finitely many Kraus operators K_l with Σ K_l† K_l = I; reason: every completely positive trace-preserving map in finite dimension has such a representation
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 3 (Monotonicity under Local Operations), p. 19

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 3 (Monotonicity under Local Operations), Eq. (27), p. 19: local quantum channels
do not increase the conditional multipartite mutual information (24) of a quantum-classical state
`Σ_t p_t ρ_t ⊗ |t⟩⟨t|_R`: if `π_t = (Λ_1 ⊗ ⋯ ⊗ Λ_k)(ρ_t)` for channels `Λ_v` (Kraus operators
`K v`, output spaces `Q' v` arbitrary), then `I(Q_1 : … : Q_k | R)_π ≤ I(Q_1 : … : Q_k | R)_ρ`.
The printed case `Λ^{Q_1} ⊗ id` is `Λ_v = id` for `v ≠ 1`. -/
theorem lemma_18_3 {V : Type} [Fintype V] [DecidableEq V] {Q Q' : V → Type} [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Fintype (Q' v)] [∀ v, DecidableEq (Q' v)]
    {R : Type} [Fintype R] [DecidableEq R] (p : R → ℝ) (hp : IsProb p)
    (ρ : R → Matrix (∀ v, Q v) (∀ v, Q v) ℂ) (hρ : ∀ t, IsState (ρ t))
    {r : V → ℕ} (K : ∀ v, Fin (r v) → Matrix (Q' v) (Q v) ℂ) (hK : ∀ v, IsKraus (K v)) :
    condMultiMI p (fun t => localChannel K (ρ t)) ≤ condMultiMI p ρ := by sorry

end ProductStateApprox
