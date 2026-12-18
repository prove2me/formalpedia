-- Prove2me | Theorems.hex_a4.hex_5b.Thm_QMA2QuantumSep_corollary_6_2
-- name    : QMA2QuantumSep.corollary_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:43.262226+00:00
-- url     : https://prove2.me/theorems/a45b0643-c921-557b-9609-d9153a1d9390
-- title:
--   Corollary 6.2: for $\varepsilon+\delta<2/3$, every $(\varepsilon,\delta)$-disentangler with output dimension $D$ has $m=\Omega_{\varepsilon,\delta}(\sqrt D)$ input qubits
-- statement:
--   Fix constants $\varepsilon,\delta\ge0$ with $\varepsilon+\delta<2/3$. Then every $(\varepsilon,\delta)$-disentangler with output dimension $D$ requires $m=\Omega_{\varepsilon,\delta}(\sqrt D)$ input qubits: there are $C>0$ and $D_0$, depending only on $(\varepsilon,\delta)$, such that every $(\varepsilon,\delta)$-disentangler $\Lambda:B(\mathbb C^{2^m})\to B(\mathbb C^D\otimes\mathbb C^D)$ with $D\ge D_0$ has $m\ge C\sqrt D$.
--
--   Differences from the source:
--   - encoding: Ω_{ε,δ}(·) as D → ∞ → ∃ C > 0, ∃ D₀, ∀ D ≥ D₀, … ≥ C·(·), with C, D₀ chosen after (ε,δ) and before D, uniformly over everything else; reason: the standard meaning of Ω with the hidden constant depending only on the fixed constants; a D₀ is needed (N_D = ∅ for D < 16)
--   - encoding: Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D) a quantum channel; trace distance ½‖·‖₁; separable states → Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, completely positive (published IsCompletelyPositive: Λ ⊗ id_n positive for all n) and trace preserving; traceDist = ½·WildeQIT.traceNorm; IsSeparable = convex hull of ρ_A ⊗ ρ_B; reason: same objects (Definition 2.1, §3); m input qubits index ℂ^{2^m} by bit strings
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Corollary 6.2, p. 17

import Mathlib
import Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Corollary 6.2 (arXiv:2609.02865v1, p. 17). Fix constants `ε, δ ≥ 0` with `ε + δ < 2/3`. Then
every `(ε, δ)`-disentangler with output dimension `D` requires `m = Ω_{ε,δ}(√D)` input qubits:
there are `C > 0` and `D₀`, depending only on `(ε, δ)`, such that every `(ε, δ)`-disentangler
`Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D)` with `D ≥ D₀` has `m ≥ C √D`. -/
theorem corollary_6_2 (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hεδ : ε + δ < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ m : ℕ,
      ∀ Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, IsDisentangler Λ ε δ →
        C * Real.sqrt D ≤ m := by sorry

end QMA2QuantumSep
