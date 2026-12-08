-- Prove2me | Theorems.hex_d0.hex_62.Thm_NoLowDegTest_theorem_3_5
-- name    : NoLowDegTest.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:16.380818+00:00
-- url     : https://prove2.me/theorems/d062cb61-9ff5-50dc-aba2-31f044b473d5
-- title:
--   Theorem 3.5 — $\gamma\le1/3-\delta$ forces every $\varepsilon$-tester for $P_C$ to use $t+1$ copies
-- statement:
--   Fix $\varepsilon<1-\pi/4$ and $\delta>0$. There is $N$ (depending only on $\varepsilon,\delta$) such that for every $n\ge N$, every prime $q$, every linear code $C\subseteq\mathbb F_q^n$ and every $t\in\mathbb N$: if $\gamma:=\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2}+t(t-1)/n\le\tfrac13-\delta$, then every $\varepsilon$-tester for $P_C$ requires at least $t+1$ copies.
--
--   Differences from the source:
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
--   - encoding: "every ε-tester requires at least T copies" → for every k and every M with IsTester (P) ε k M, T ≤ k; reason: Definition 2.1 with the infidelity distance; a tester is the accepting operator 0 ≤ M ≤ I of the two-outcome measurement
--   - reading: "Let C ⊆ F_q^n be a linear code … For all sufficiently large n" (circular order) → ∃ N depending on (ε, δ), ∀ n ≥ N, ∀ q prime, ∀ C ⊆ F_q^n, ∀ t; reason: the proof takes n_{ε,δ} from Lemma 3.13, which depends on ε and δ only
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.5, p. 12

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Theorem 3.5, arXiv:2608.00265v1, p. 12: let `C ⊆ F_q^n` be a linear code and
`γ = √(1 − p^t_dec(C^⊥)²) + t(t−1)/n`. Fix `ε < 1 − π/4` and `δ > 0`. For all sufficiently large `n`
(a threshold depending on `ε, δ` only), if `γ ≤ 1/3 − δ` then every `ε`-tester for `P_C` requires at
least `t + 1` copies. -/
theorem theorem_3_5 (ε : ℝ) (hε : ε < 1 - Real.pi / 4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (q : ℕ) [Fact q.Prime] (C : Submodule (ZMod q) (Fin n → ZMod q))
      (t : ℕ),
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (n : ℝ) ≤ 1 / 3 - δ →
      ∀ (k : ℕ) (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ), IsTester (PC C) ε k M →
        t + 1 ≤ k := by sorry

end NoLowDegTest
