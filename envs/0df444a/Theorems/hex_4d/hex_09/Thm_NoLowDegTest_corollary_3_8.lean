-- Prove2me | Theorems.hex_4d.hex_09.Thm_NoLowDegTest_corollary_3_8
-- name    : NoLowDegTest.corollary_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:17.624558+00:00
-- url     : https://prove2.me/theorems/4d096879-d03d-5538-b2bf-77cd32610f28
-- title:
--   Corollary 3.8 — $D_{\mathrm{tr}}(\rho^t_C,\rho^t_{\mathrm{Haar}})\le\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}+t(t-1)/n$
-- statement:
--   Let $q$ be prime, $n\ge1$, $C\subseteq\mathbb F_q^n$ a linear code and $t\in\mathbb N$. Then
--   $$D_{\mathrm{tr}}(\rho^t_C,\rho^t_{\mathrm{Haar}})\le\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}+\frac{t(t-1)}n=:\gamma,$$
--   so (Definition 3.6) the uniform distribution over $C$-codeword states is a $\gamma$-approximate $t$-design.
--
--   Differences from the source:
--   - encoding: n-dimensional Haar-random states, n ≥ 1 implicit → [Nonempty ι]; reason: the Haar measure on pure states of ℂ^ι needs n ≥ 1
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
--   - reading: "therefore … is a γ-approximate t-design" (Definition 3.6 takes ε ∈ [0, 1]) → the defining inequality D_tr(ρ^t_C, ρ^t_Haar) ≤ γ, for every value of γ; reason: the design clause is Definition 3.6 applied to the same inequality; γ may exceed 1, where the inequality is still the content
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 3.8, p. 13

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Corollary 3.8, arXiv:2608.00265v1, p. 13: for every linear code `C ⊆ F_q^n`,
`D_tr(ρ^t_C, ρ^t_Haar) ≤ √(1 − p^t_decode(C^⊥)²) + t(t−1)/n =: γ`; i.e. (Definition 3.6) the uniform
distribution over `C`-codeword states is a `γ`-approximate `t`-design. -/
theorem corollary_3_8 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    traceNorm (rho C t - rhoHaar ι t) / 2 ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (Fintype.card ι : ℝ) := by sorry

end NoLowDegTest
