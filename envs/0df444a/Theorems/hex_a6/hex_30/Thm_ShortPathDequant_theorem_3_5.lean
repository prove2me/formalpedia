-- Prove2me | Theorems.hex_a6.hex_30.Thm_ShortPathDequant_theorem_3_5
-- name    : ShortPathDequant.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:48.193481+00:00
-- url     : https://prove2.me/theorems/a63019ee-5a9d-56dc-a7a8-b63f038f21dd
-- title:
--   Successful-set bound in the local-Lipschitz regime
-- statement:
--   Fix $\eta\in(0,1)$. For every weighted MAX-$k$-CSP instance with at least one constraint and every optimum $x^*$, the set $S^{\mathrm{lip}}_\eta=B_{\mathrm{light}}(x^*,r^{\mathrm{lip}}_\eta)$ satisfies the following.
--
--   1. $S^{\mathrm{lip}}_\eta\subseteq T_\eta$.
--   2. For every $x\in S^{\mathrm{lip}}_\eta$, the restricted Hamming ball $B_{\mathrm{light}}(x,r^{\mathrm{lip}}_\eta)$ contains an optimum assignment.
--   3. $|S^{\mathrm{lip}}_\eta|\ge2^{\kappa^{\mathrm{lip}}_\eta n-o(n)}$ with $\kappa^{\mathrm{lip}}_\eta=\frac12h(\theta_\eta)$, $\theta_\eta=\frac{\eta|H_{\min}|}{\Lambda_{\max}\Sigma}$.
--   4. $|B_{\mathrm{light}}(x,r^{\mathrm{lip}}_\eta)|=|S^{\mathrm{lip}}_\eta|$ for every $x\in\{-1,1\}^n$. In particular, the region is searched in $|S^{\mathrm{lip}}_\eta|$ enumeration steps.
--
--   The $o(n)$ term does not depend on the instance (it is fixed with $k$ and $\eta$). This is the successful-set exponent of the goal theorem.
--
--   Differences from the source:
--   - encoding: o(n) / for all sufficiently large n → a function f with f(n)/n → 0 chosen before n and the instance, with the bound stated for every n (no threshold n₀) (depending only on k and η); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 3.5, p. 17–18 (PDF 19–20)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 3.5** (Successful-set bound in the local-Lipschitz regime), arXiv:2604.12131v1,
pp. 17–18 (PDF 19–20).

Fix `k` and `η ∈ (0, 1)`. There is `g = o(n)` such that for every weighted MAX-k-CSP instance
with `m ≥ 1` constraints on `n` variables and every optimum `x*`, the set
`S^lip_η = B_light(x*, r^lip_η)` satisfies:
1. `S^lip_η ⊆ T_η`;
2. for every `x ∈ S^lip_η`, `B_light(x, r^lip_η)` contains an optimum assignment;
3. `|S^lip_η| ≥ 2^{κ^lip_η n − g(n)}` with `κ^lip_η = ½ h(θ_η)`;
4. `|B_light(x, r^lip_η)| = |S^lip_η|` for every `x ∈ {−1, 1}^n` (so the region is searched in
   `|S^lip_η|` steps). -/
theorem theorem_3_5 (k : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
      ∀ xstar : Cube n, I.H xstar = Hmin I.H →
        I.lipSuccessfulSet η xstar ⊆ thresholdSet I.H η ∧
        (∀ x ∈ I.lipSuccessfulSet η xstar,
          ∃ y ∈ restrictedBall I.light x (I.rLip η), I.H y = Hmin I.H) ∧
        (2 : ℝ) ^ (h (I.theta η) / 2 * n - g n) ≤ (I.lipSuccessfulSet η xstar).card ∧
        ∀ x : Cube n,
          (restrictedBall I.light x (I.rLip η)).card = (I.lipSuccessfulSet η xstar).card := by sorry

end ShortPathDequant
