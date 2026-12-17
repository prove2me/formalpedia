-- Prove2me | Theorems.hex_86.hex_36.Thm_OptLindbladSim_lemma_7_2
-- name    : OptLindbladSim.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:13.363963+00:00
-- url     : https://prove2.me/theorems/8636cb80-3cce-5e13-9e1d-51b792853abe
-- title:
--   Lemma 7.2 — choosing the degree: q = ⌈c(τ + L_ε/log(e + L_ε/τ))⌉ gives q ≥ C_0τ, η_q ≤ ε/20, and q = O(τ + log(1/ε)/log(e + log(1/ε)/τ)) if 2τ > ε
-- statement:
--   There are universal constants $c>0$ and $C'$ such that for all $0<\varepsilon\le1/2$ and $\tau>0$, with $L_\varepsilon=\log(20/\varepsilon)$ and $q=\lceil c(\tau+L_\varepsilon/\log(e+L_\varepsilon/\tau))\rceil$ (91): $q\ge C_0\tau$, $\eta_q=\sqrt\tau(C_0\tau/q)^q\le\varepsilon/20$, and if $2\tau>\varepsilon$ then $q\le C'(\tau+\log(1/\varepsilon)/\log(e+\log(1/\varepsilon)/\tau))$ (92). Here $C_0=165888e$.
--
--   Differences from the source:
--   - reading: "there is a universal constant C_0" → C_0 := 165888e (OptLindbladSim.C0), the same constant in Propositions 6.2, 6.4, A.3, Lemma 7.2 and η_q; reason: decision D3: the proof of Proposition 6.2 (p. 58) takes C = 8e and "C_0 ≥ 20736C"; a fixed value implies the printed existence and lets the later items name the same C_0
--   - reading: q = O(τ + log(1/ε)/log(e + log(1/ε)/τ)) (92) → q ≤ C′(τ + log(1/ε)/log(e + log(1/ε)/τ)) with one constant C′ chosen, like c, before ε and τ; reason: O(·) with a universal constant (decision D1)
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 7.2, p. 31

import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

/-- Lemma 7.2 (Choosing the polynomial degree), arXiv:2609.18757v2, p. 31: there is a universal
`c > 0` (and a universal constant `C'` for the `O(·)` of (92)) such that for all `0 < ε ≤ 1/2` and
`τ > 0`, with `L_ε = log(20/ε)`, `q = ⌈c(τ + L_ε/log(e + L_ε/τ))⌉` (91) satisfies `q ≥ C_0τ` and
`η_q ≤ ε/20`, and, if `2τ > ε`, `q ≤ C'(τ + log(1/ε)/log(e + log(1/ε)/τ))` (92). -/
theorem lemma_7_2 :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, ∀ ε τ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < τ →
      C0 * τ ≤ (⌈c * (τ + Real.log (20 / ε) /
          Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ : ℝ) ∧
      etaQ τ ⌈c * (τ + Real.log (20 / ε) /
          Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ ≤ ε / 20 ∧
      (ε < 2 * τ →
        (⌈c * (τ + Real.log (20 / ε) / Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ : ℝ) ≤
          C' * (τ + Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / τ))) := by sorry

end OptLindbladSim
