-- Prove2me | Theorems.hex_aa.hex_33.Thm_EisertEntQIT_QuantumGames_example_6_2
-- name    : EisertEntQIT.QuantumGames.example_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:23.242301+00:00
-- url     : https://prove2.me/theorems/aa33f280-f43b-5442-a068-ff2f5dff00b0
-- title:
--   Example 6.2 — with $S^{(6.2)}$, $(Q,Q)$ is the unique Pareto-optimal Nash equilibrium of the quantum Prisoners' Dilemma, pay-off 3
-- statement:
--   Quantum Prisoners' Dilemma with initial state $\psi_{CC}=(|00\rangle+i|11\rangle)/\sqrt2$, both players restricted to $S^{(6.2)}=\{U(\theta,\phi):\theta\in[0,\pi],\ \phi\in[0,\pi/2]\}$, $U(\theta,\phi)=\begin{pmatrix}e^{i\phi}\cos\frac\theta2&\sin\frac\theta2\\-\sin\frac\theta2&e^{-i\phi}\cos\frac\theta2\end{pmatrix}$.
--
--   1. $C=U(0,0)$, $D=U(\pi,0)$ (6.28) and $Q=\mathrm{diag}(i,-i)=U(0,\pi/2)$ (6.31).
--   2. For all angles in the ranges above, Alice's pay-off is (6.29)
--   $P_A=3|\cos(\phi_A+\phi_B)\cos\frac{\theta_A}2\cos\frac{\theta_B}2|^2+5|\sin\phi_A\cos\frac{\theta_A}2\sin\frac{\theta_B}2-\cos\phi_B\cos\frac{\theta_B}2\sin\frac{\theta_A}2|^2+|\sin(\phi_A+\phi_B)\cos\frac{\theta_A}2\cos\frac{\theta_B}2+\sin\frac{\theta_A}2\sin\frac{\theta_B}2|^2$
--   and Bob's is (6.30), the same with the middle term $5|\sin\phi_B\cos\frac{\theta_B}2\sin\frac{\theta_A}2-\cos\phi_A\cos\frac{\theta_A}2\sin\frac{\theta_B}2|^2$.
--   3. $P_A(U(\theta_A,\phi_A),Q)=\cos^2\frac{\theta_A}2\,(3\sin^2\phi_A+\cos^2\phi_A)\le3$ for all $\theta_A\in[0,\pi]$, $\phi_A\in[0,\pi/2]$ (6.32).
--   4. $(D,D)$ is not a Nash equilibrium.
--   5. $(Q,Q)$ is a Nash equilibrium with $P_A(Q,Q)=P_B(Q,Q)=3$ (6.33)-(6.34).
--   6. It is the unique Nash equilibrium up to the equivalence (6.4): every Nash equilibrium $(\mathcal E_A,\mathcal E_B)$ in $S^{(6.2)}\times S^{(6.2)}$ has $\mathcal E_A\sim Q$ and $\mathcal E_B\sim Q$.
--   7. $(Q,Q)$ is Pareto optimal.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - reading: Eq. (6.32) quantifies "for all θ_A ∈ [0,π] and φ_B ∈ [0,π/2]" → for all θ_A ∈ [0,π] and φ_A ∈ [0,π/2]; reason: the formula involves only θ_A and φ_A (E_A = U(θ_A, φ_A)); φ_B is a typo
--   - reading: Eq. (6.30) is labelled P_A(θ_A, φ_A, θ_B, θ_B) → Bob's pay-off P_B(U(θ_A,φ_A), U(θ_B,φ_B)) (and (6.29) read with arguments (θ_A, φ_A, θ_B, φ_B)); reason: the text introduces (6.30) as "the expected pay-off of Bob"; the printed argument lists repeat θ_B where φ_B is meant
--   - reading: "This Nash equilibrium is unique" (strategies identified by (6.4), whose second clause prints P_A(E'_A, E_B)) → every Nash equilibrium (E_A, E_B) of S(6.2) × S(6.2) has E_A equivalent to Q and E_B equivalent to Q, equivalence with both pay-offs P_A and P_B as in the sentence after (6.4); reason: p. 107 identifies equivalent strategies; U(π, φ) = D for every φ, so uniqueness is meant up to this identification
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.2, p. 110

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

namespace EisertEntQIT.QuantumGames

/-- **Example 6.2** (Eisert, arXiv:quant-ph/0610253v1, pp. 110-112). In the quantum Prisoners'
Dilemma with initial state `ψ_CC = (|00⟩ + i|11⟩)/√2` and both players restricted to
`S^(6.2) = {U(θ, φ) : θ ∈ [0, π], φ ∈ [0, π/2]}`:
* `C = U(0, 0)`, `D = U(π, 0)` (6.28) and `Q = diag(i, −i) = U(0, π/2)` (6.31);
* the pay-offs of Alice and Bob are given explicitly by (6.29) and (6.30);
* `P_A(U(θ_A, φ_A), Q) = cos²(θ_A/2)(3 sin² φ_A + cos² φ_A) ≤ 3` (6.32);
* `(D, D)` is no longer a Nash equilibrium;
* `(Q, Q)` is a Nash equilibrium with `P_A(Q, Q) = P_B(Q, Q) = 3` (6.33)-(6.34);
* it is the unique Nash equilibrium, strategies being identified up to the equivalence (6.4);
* it is Pareto optimal. -/
theorem example_6_2 :
    opC = twoParam 0 0 ∧ opD = twoParam Real.pi 0 ∧ opQ = twoParam 0 (Real.pi / 2) ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ φA ∈ Set.Icc 0 (Real.pi / 2),
      ∀ θB ∈ Set.Icc 0 Real.pi, ∀ φB ∈ Set.Icc 0 (Real.pi / 2),
      pdPayoffA (twoParam θA φA) (twoParam θB φB) =
          3 * |Real.cos (φA + φB) * Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.sin φA * Real.cos (θA / 2) * Real.sin (θB / 2) -
                Real.cos φB * Real.cos (θB / 2) * Real.sin (θA / 2)| ^ 2 +
            |Real.sin (φA + φB) * Real.cos (θA / 2) * Real.cos (θB / 2) +
                Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2 ∧
      pdPayoffB (twoParam θA φA) (twoParam θB φB) =
          3 * |Real.cos (φA + φB) * Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.sin φB * Real.cos (θB / 2) * Real.sin (θA / 2) -
                Real.cos φA * Real.cos (θA / 2) * Real.sin (θB / 2)| ^ 2 +
            |Real.sin (φA + φB) * Real.cos (θA / 2) * Real.cos (θB / 2) +
                Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2) ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ φA ∈ Set.Icc 0 (Real.pi / 2),
      pdPayoffA (twoParam θA φA) opQ =
          Real.cos (θA / 2) ^ 2 * (3 * Real.sin φA ^ 2 + Real.cos φA ^ 2) ∧
      pdPayoffA (twoParam θA φA) opQ ≤ 3) ∧
    ¬ IsNashEquilibrium S62 S62 pdPayoffA pdPayoffB opD opD ∧
    IsNashEquilibrium S62 S62 pdPayoffA pdPayoffB opQ opQ ∧
    pdPayoffA opQ opQ = 3 ∧ pdPayoffB opQ opQ = 3 ∧
    (∀ EA EB : Op, IsNashEquilibrium S62 S62 pdPayoffA pdPayoffB EA EB →
      StrategyEquivA S62 pdPayoffA pdPayoffB EA opQ ∧
        StrategyEquivB S62 pdPayoffA pdPayoffB EB opQ) ∧
    IsParetoOptimal S62 S62 pdPayoffA pdPayoffB opQ opQ := by sorry

end EisertEntQIT.QuantumGames
