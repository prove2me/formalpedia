-- Prove2me | Theorems.hex_a6.hex_fd.Thm_EisertEntQIT_QuantumGames_example_6_5
-- name    : EisertEntQIT.QuantumGames.example_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:12:05.401181+00:00
-- url     : https://prove2.me/theorems/a6fdf016-6dd6-5b86-b7da-b91198d02748
-- title:
--   Example 6.5 — Alice's max-min pay-off rises from 1 to 3 and she leaves $D$ exactly above $\Gamma=\arcsin(1/\sqrt5)$ (corrected: $J=\exp(i\frac\gamma2D\otimes D)$)
-- statement:
--   Prisoners' Dilemma with initial state $J(\gamma)|00\rangle$, $J(\gamma)=\exp(i\frac\gamma2D\otimes D)$, $\gamma\in[0,\pi/2]$, measurement vectors $(X_x\otimes X_y)J(\gamma)|00\rangle$; Alice may use $S^{(6.2)}$, Bob any classical mixture $p_BC+(1-p_B)D$. Let $g_\gamma(U)=\min_{p_B\in[0,1]}P_A(U,p_BC+(1-p_B)D)$ and $m(\gamma)=\max_{U\in S^{(6.2)}}g_\gamma(U)$ (6.61), $\Gamma=\arcsin(1/\sqrt5)$. Then:
--
--   1. $J(\pi/2)|00\rangle=\psi_{CC}$ and $J(0)|00\rangle=|00\rangle$;
--   2. $m(0)=1$, $m(\pi/2)=3$, and $g_{\pi/2}(M)=3$;
--   3. $m$ is monotone increasing (non-decreasing) on $[0,\pi/2]$;
--   4. for $\gamma\in[0,\pi/2]$: some $U\in S^{(6.2)}$ has $g_\gamma(U)>g_\gamma(D)$ if and only if $\gamma>\Gamma$ (6.62), and $|\Gamma-0.4636|<5\cdot10^{-5}$;
--   5. $g_\gamma(D)=m(\gamma)$ for $\gamma\in[0,\Gamma]$, and there is $\varepsilon>0$ with $g_\gamma(Q)=m(\gamma)>g_\gamma(D)$ for $\gamma\in(\Gamma,\Gamma+\varepsilon)$: at the threshold the optimal strategy changes discontinuously from $D$ to $Q$.
--
--   Differences from the source:
--   - correction: J = exp(iγ D ⊗ D) (6.55), "the case γ = π/2 corresponds to the above case with a maximally entangled initial state" → J(γ) = exp(i(γ/2) D ⊗ D); reason: since (D ⊗ D)² = 1 the printed gate gives J|00⟩ = cos γ|00⟩ + i sin γ|11⟩, a product state at γ = π/2; then m(π/2) = 1 ≠ 3 and m already exceeds 1 at γ = 0.4 < Γ (numerically m(0.4) ≈ 2.36), contradicting (6.62) and Fig. 6.7. With the factor 1/2 of the source paper [E6] the state is ψ_CC at γ = π/2, and m(0) = 1, m(π/2) = 3 and the threshold arcsin(1/√5) all hold (P_A(Q,D) = 5 sin²γ, P_A(Q,C) = 3 − 2 sin²γ)
--   - reading: "For any value of γ ∈ [0, 1]" → γ ∈ [0, π/2]; reason: the parameter range fixed two sentences earlier and on the axis of Fig. 6.7
--   - reading: "the initial state of the game was fixed, ρ = |ψ⟩⟨ψ| with |ψ⟩ = (|00⟩ + i|00⟩)/√2" → ψ_CC = (|00⟩ + i|11⟩)/√2 of (6.11), stated as J(π/2)|00⟩ = ψ_CC; reason: typo for Eq. (6.11)
--   - reading: "m is a monotone increasing function of γ" → MonotoneOn m [0, π/2] (non-decreasing); reason: m is constant (= 1) on [0, Γ], as Fig. 6.7 shows, so strict increase is not meant
--   - reading: "Alice should deviate from the strategy D if and only if the degree of entanglement exceeds a certain threshold value Γ"; "at the threshold she should discontinuously change her strategy from D to Q" → some E_A ∈ S(6.2) guarantees strictly more than D iff γ > Γ; D attains m(γ) on [0, Γ] and Q attains it (D does not) on (Γ, Γ + ε); reason: "deviate" read as "a strictly better guaranteed pay-off exists"; the threshold is a value of γ
--   - reading: E(ρ) = −sin²(γ) log₂(sin²(γ)) − cos²(γ) log₂(cos²(γ)) → not stated; reason: a remark on the initial state, not a claim of the example; under the corrected gate the entropy of entanglement is h(sin²(γ/2))
--   - encoding: max over S(6.2), min over p_B ∈ [0,1]; Γ = 0.4636 → sSup / sInf of the value sets (nonempty, bounded, attained); |Γ − 0.4636| < 0.00005; reason: no junk values on these sets; the decimal is the rounding of arcsin(1/√5) = 0.46365
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.5, p. 116

import Mathlib
import Definitions.hex_d3.hex_77.Def_EisertEntQIT_QuantumGames_EntanglingGate

namespace EisertEntQIT.QuantumGames

/-- **Example 6.5** (corrected: `J = exp(i(γ/2) D ⊗ D)`, `γ ∈ [0, π/2]`) (Eisert,
arXiv:quant-ph/0610253v1, pp. 116-117). In the Prisoners' Dilemma with initial state `J(γ)|00⟩`
and measurement vectors `(X_x ⊗ X_y)J(γ)|00⟩`, where Alice may use any strategy of `S^(6.2)` and Bob
any classical mixture `p_B C + (1 − p_B) D`, the max-min pay-off
`m(γ) = max_{E_A ∈ S^(6.2)} min_{p_B ∈ [0,1]} P_A(E_A, E_B)` (6.61) satisfies:
* `J(π/2)|00⟩ = ψ_CC` (maximally entangled) and `J(0)|00⟩ = |00⟩` (product);
* `m(0) = 1`, `m(π/2) = 3`, and `m(π/2)` is achieved by `M`;
* `m` is monotone increasing on `[0, π/2]`;
* Alice gains by deviating from `D` (some `E_A ∈ S^(6.2)` guarantees more than `D`) if and only if
  `γ` exceeds `Γ = arcsin(1/√5) ≈ 0.4636` (6.62);
* `D` is optimal for `γ ≤ Γ`, and just above the threshold `Q` is optimal: at `Γ` the optimal
  strategy changes discontinuously from `D` to `Q`. -/
theorem example_6_5 :
    psiGamma (Real.pi / 2) = psiCC ∧ psiGamma 0 = ket00 ∧
    maxminPayoff 0 = 1 ∧ maxminPayoff (Real.pi / 2) = 3 ∧
    guaranteedPayoff (Real.pi / 2) opM = 3 ∧
    MonotoneOn maxminPayoff (Set.Icc 0 (Real.pi / 2)) ∧
    (∀ γ ∈ Set.Icc 0 (Real.pi / 2),
      (∃ EA ∈ S62, guaranteedPayoff γ opD < guaranteedPayoff γ EA) ↔
        Real.arcsin (1 / Real.sqrt 5) < γ) ∧
    |Real.arcsin (1 / Real.sqrt 5) - 0.4636| < 0.00005 ∧
    (∀ γ ∈ Set.Icc 0 (Real.arcsin (1 / Real.sqrt 5)), guaranteedPayoff γ opD = maxminPayoff γ) ∧
    (∃ ε > 0, ∀ γ ∈ Set.Ioo (Real.arcsin (1 / Real.sqrt 5)) (Real.arcsin (1 / Real.sqrt 5) + ε),
      guaranteedPayoff γ opQ = maxminPayoff γ ∧ guaranteedPayoff γ opD < maxminPayoff γ) := by sorry

end EisertEntQIT.QuantumGames
