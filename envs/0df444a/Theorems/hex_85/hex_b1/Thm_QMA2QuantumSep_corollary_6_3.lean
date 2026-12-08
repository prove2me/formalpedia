-- Prove2me | Theorems.hex_85.hex_b1.Thm_QMA2QuantumSep_corollary_6_3
-- name    : QMA2QuantumSep.corollary_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:10.950992+00:00
-- url     : https://prove2.me/theorems/85b1db1f-d518-5c00-adf7-c5988843c2c9
-- title:
--   Corollary 6.3: for $2/3<\varepsilon+\delta<1$, every $(\varepsilon,\delta)$-disentangler has $m=\Omega_{\varepsilon,\delta}(D^{1/\lceil\log_{4/3}(2/\eta)\rceil})$ input qubits
-- statement:
--   Fix constants $\varepsilon,\delta\ge0$ with $2/3<\varepsilon+\delta<1$ and let $\eta=1-\varepsilon-\delta$, $k=\lceil\log_{4/3}(2/\eta)\rceil$. Then every $(\varepsilon,\delta)$-disentangler with output dimension $D$ requires $m=\Omega_{\varepsilon,\delta}(D^{1/k})$ input qubits: there are $C>0$ and $D_0$, depending only on $(\varepsilon,\delta)$, such that every $(\varepsilon,\delta)$-disentangler $\Lambda:B(\mathbb C^{2^m})\to B(\mathbb C^D\otimes\mathbb C^D)$ with $D\ge D_0$ has $m\ge C\,D^{1/k}$. The exponent is the printed one.
--
--   Differences from the source:
--   - encoding: Ω_{ε,δ}(·) as D → ∞ → ∃ C > 0, ∃ D₀, ∀ D ≥ D₀, … ≥ C·(·), with C, D₀ chosen after (ε,δ) and before D, uniformly over everything else; reason: the standard meaning of Ω with the hidden constant depending only on the fixed constants; a D₀ is needed (N_D = ∅ for D < 16)
--   - encoding: Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D) a quantum channel; trace distance ½‖·‖₁; separable states → Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, completely positive (published IsCompletelyPositive: Λ ⊗ id_n positive for all n) and trace preserving; traceDist = ½·WildeQIT.traceNorm; IsSeparable = convex hull of ρ_A ⊗ ρ_B; reason: same objects (Definition 2.1, §3); m input qubits index ℂ^{2^m} by bit strings
--   - encoding: k = ⌈log_{4/3}(2/η)⌉ and D^{1/k} → ⌈Real.logb (4/3) (2/(1 − ε − δ))⌉₊ and the real power (D:ℝ)^(1/k); reason: 2/η > 6 on this range, so the logarithm is positive and the natural ceiling is the ceiling (k ≥ 7)
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Corollary 6.3, p. 17

import Mathlib
import Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Corollary 6.3 (arXiv:2609.02865v1, p. 17). Fix constants `ε, δ ≥ 0` with `2/3 < ε + δ < 1` and
let `η = 1 − ε − δ`. Then every `(ε, δ)`-disentangler with output dimension `D` requires
`m = Ω_{ε,δ}(D^{1/⌈log_{4/3}(2/η)⌉})` input qubits: there are `C > 0` and `D₀`, depending only on
`(ε, δ)`, such that every `(ε, δ)`-disentangler `Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D)` with `D ≥ D₀` has
`m ≥ C · D^{1/k}`, `k = ⌈log_{4/3}(2/η)⌉` (the printed exponent). -/
theorem corollary_6_3 (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h₁ : 2 / 3 < ε + δ) (h₂ : ε + δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ m : ℕ,
      ∀ Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, IsDisentangler Λ ε δ →
        C * (D : ℝ) ^ ((1 : ℝ) / (⌈Real.logb (4 / 3) (2 / (1 - ε - δ))⌉₊ : ℝ)) ≤ m := by sorry

end QMA2QuantumSep
