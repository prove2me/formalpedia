-- Prove2me | Theorems.hex_5f.hex_75.Thm_ApproxStabilizerRank_clifford_averaging_tensor_power
-- name    : ApproxStabilizerRank.clifford_averaging_tensor_power
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-15T23:28:26.385465+00:00
-- url     : https://prove2.me/theorems/5f7561da-047c-57b4-a1a8-ae18cfe6f880
-- title:
--   Clifford averaging of tensor powers at squared error $1/16$
-- statement:
--   Let $T_n=|T\rangle^{\otimes n}$, where $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$. Write $\chi$ for stabilizer rank with arbitrary complex coefficients. Suppose $n\ge 0$, $0\le\delta<1$ and an arbitrary complex $n$-qubit vector $\psi$ satisfies $\|\psi-T_n\|_2\le\delta$.
--
--   For every integer $k\ge 1$ there exists an $nk$-qubit vector $v$ such that
--
--   $$
--   \langle T_{nk},v\rangle=1,\qquad \|v-T_{nk}\|_2^2\le\frac1{16},
--   $$
--
--   and
--
--   $$
--   (1-\delta^2)^k\,\chi(v)\le17\,\chi(\psi)^k.
--   $$
--
--   This puts an approximation at arbitrary error into the normalization used for the two reflected triangles. The bound is independent of the choice of exponential rate.
-- source:
--   Lower bounds on approximate stabilizer rank for T states, unpublished working draft of 15 December 2026, §1, Proposition 1, pp. 1–2, and §9.6, final paragraph on p. 37 (tensor powers, projection and the choice L = ⌈16 q⁻ᵏ⌉). See also A. R. Kalra and P. Sinha, https://arxiv.org/abs/2503.04101, §5.

import Definitions.hex_93.hex_34.Def_StabilizerRank
open StabilizerRank
open scoped BigOperators

namespace ApproxStabilizerRank

theorem clifford_averaging_tensor_power (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1)
    (ψ : QState n)
    (hψ : (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2)
    (k : ℕ) (hk : 0 < k) :
    let T : QState (n * k) := fun x => ∏ j : Fin (n * k),
        ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
          else (1 : ℂ)) / (Real.sqrt 2 : ℂ))
    ∃ v : QState (n * k),
      (∑ x, star (T x) * v x) = 1 ∧
      (∑ x, ‖v x - T x‖ ^ 2) ≤ (1 : ℝ) / 16 ∧
      (1 - δ ^ 2) ^ k * (stabRank v : ℝ) ≤ 17 * (stabRank ψ : ℝ) ^ k := by sorry

end ApproxStabilizerRank
