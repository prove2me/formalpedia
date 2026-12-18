-- Prove2me | Theorems.hex_66.hex_43.Thm_NoLowDegTest_theorem_3_2
-- name    : NoLowDegTest.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:12.829824+00:00
-- url     : https://prove2.me/theorems/6643d77f-be40-51b9-9950-33cd418ac472
-- title:
--   Theorem 3.2 — decodability of $C^\perp$ implies indistinguishability of $\rho^t_C$ and $\rho^t_{\mathrm{all}}$
-- statement:
--   Let $q$ be prime and $t\in\mathbb N$. For every linear code $C\subseteq\mathbb F_q^n$,
--   $$\tfrac12\|\rho^t_C-\rho^t_{\mathrm{all}}\|_1\le\sqrt{1-p^t_{\mathrm{decode}}(C^\perp)^2},$$
--   where $\rho^t_V=\mathbb E_{v\sim V}|\psi_v\rangle\langle\psi_v|^{\otimes t}$ and $p^t_{\mathrm{decode}}$ is the MAP success probability against $e_t\sim\mathcal E^t_{n,q}$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.2, p. 11

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Theorem 3.2, arXiv:2608.00265v1, p. 11 (decodability implies indistinguishability): for every
linear code `C ⊆ F_q^n`, `½‖ρ^t_C − ρ^t_all‖₁ ≤ √(1 − p^t_decode(C^⊥)²)`. -/
theorem theorem_3_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    traceNorm (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) / 2 ≤
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) := by sorry

end NoLowDegTest
