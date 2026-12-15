-- Prove2me | Theorems.hex_71.hex_f6.Thm_EisertEntQIT_QuantumGames_example_6_1
-- name    : EisertEntQIT.QuantumGames.example_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:30.586598+00:00
-- url     : https://prove2.me/theorems/71f692f9-d0f1-562b-96b4-0466ba91c72e
-- title:
--   Example 6.1 — with $S^{(6.1)}$ the quantum Prisoners' Dilemma is the classical one: $(D,D)$ is the dominant and unique Nash equilibrium, pay-off 1
-- statement:
--   Quantum Prisoners' Dilemma with initial state $\psi_{CC}=(|00\rangle+i|11\rangle)/\sqrt2$, both players restricted to $S^{(6.1)}=\{U(\theta):\theta\in[0,\pi]\}$. Then $C=U(0)$, $D=U(\pi)$, and for all $\theta_A,\theta_B\in[0,\pi]$
--   $$P_A=3|\cos\tfrac{\theta_A}2\cos\tfrac{\theta_B}2|^2+5|\cos\tfrac{\theta_B}2\sin\tfrac{\theta_A}2|^2+|\sin\tfrac{\theta_A}2\sin\tfrac{\theta_B}2|^2,\qquad P_B=3|\cos\tfrac{\theta_A}2\cos\tfrac{\theta_B}2|^2+5|\sin\tfrac{\theta_B}2\cos\tfrac{\theta_A}2|^2+|\sin\tfrac{\theta_A}2\sin\tfrac{\theta_B}2|^2$$
--   (6.23)-(6.24), which are the pay-offs $\sum_{x,y}A_{xy}p_xq_y$ of the classical game in mixed strategies with cooperation probabilities $p=\cos^2(\theta_A/2)$, $q=\cos^2(\theta_B/2)$. Moreover $P_A(D,\mathcal E_B)\ge P_A(\mathcal E_A,\mathcal E_B)$ and $P_B(\mathcal E_A,D)\ge P_B(\mathcal E_A,\mathcal E_B)$ for all $\mathcal E_A,\mathcal E_B\in S^{(6.1)}$ (6.25)-(6.26); $(D,D)$ is an equilibrium in dominant strategies and the unique Nash equilibrium; $P_A(D,D)=P_B(D,D)=1$, whereas $P_A(C,C)=P_B(C,C)=3$, so $(D,D)$ is not Pareto optimal.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - reading: "this equilibrium is far from being efficient, because P_A(D,D) = P_B(D,D) = 1 instead of the Pareto optimal payoff which would be 3" → P_A(C,C) = P_B(C,C) = 3 and (D,D) is not Pareto optimal in S(6.1) × S(6.1); reason: the efficiency remark made precise with the pay-off 3 of mutual cooperation, which lies in S(6.1)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.1, p. 110

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

namespace EisertEntQIT.QuantumGames

/-- **Example 6.1** (Eisert, arXiv:quant-ph/0610253v1, p. 110). In the quantum Prisoners' Dilemma
with initial state `ψ_CC` and both players restricted to the one-parameter set
`S^(6.1) = {U(θ) : θ ∈ [0, π]}`:
`C = U(0)`, `D = U(π)`; the pay-offs are (6.23)-(6.24), i.e. those of the classical Prisoners'
Dilemma in mixed strategies with cooperation probability `cos²(θ/2)`; the inequalities
(6.25)-(6.26) hold for all `E_A, E_B ∈ S^(6.1)`; `(D, D)` is an equilibrium in dominant strategies
and the unique Nash equilibrium; `P_A(D, D) = P_B(D, D) = 1`, while `(C, C)` pays `3` to both, so
`(D, D)` is not Pareto optimal. -/
theorem example_6_1 :
    opC = rot 0 ∧ opD = rot Real.pi ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ θB ∈ Set.Icc 0 Real.pi,
      pdPayoffA (rot θA) (rot θB) =
          3 * |Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.cos (θB / 2) * Real.sin (θA / 2)| ^ 2 +
            |Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2 ∧
      pdPayoffB (rot θA) (rot θB) =
          3 * |Real.cos (θA / 2) * Real.cos (θB / 2)| ^ 2 +
            5 * |Real.sin (θB / 2) * Real.cos (θA / 2)| ^ 2 +
            |Real.sin (θA / 2) * Real.sin (θB / 2)| ^ 2 ∧
      pdPayoffA (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, pdTableA x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y) ∧
      pdPayoffB (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, pdTableB x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y)) ∧
    (∀ EA ∈ S61, ∀ EB ∈ S61,
      pdPayoffA EA EB ≤ pdPayoffA opD EB ∧ pdPayoffB EA EB ≤ pdPayoffB EA opD) ∧
    IsDominantEquilibrium S61 S61 pdPayoffA pdPayoffB opD opD ∧
    IsNashEquilibrium S61 S61 pdPayoffA pdPayoffB opD opD ∧
    (∀ EA EB : Op, IsNashEquilibrium S61 S61 pdPayoffA pdPayoffB EA EB → EA = opD ∧ EB = opD) ∧
    pdPayoffA opD opD = 1 ∧ pdPayoffB opD opD = 1 ∧
    pdPayoffA opC opC = 3 ∧ pdPayoffB opC opC = 3 ∧
    ¬ IsParetoOptimal S61 S61 pdPayoffA pdPayoffB opD opD := by sorry

end EisertEntQIT.QuantumGames
