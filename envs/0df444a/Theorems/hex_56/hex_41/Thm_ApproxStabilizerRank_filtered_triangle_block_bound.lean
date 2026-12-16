-- Prove2me | Theorems.hex_56.hex_41.Thm_ApproxStabilizerRank_filtered_triangle_block_bound
-- name    : ApproxStabilizerRank.filtered_triangle_block_bound
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-15T23:28:25.816138+00:00
-- url     : https://prove2.me/theorems/56413954-117c-52fb-aeb5-60cb26de1555
-- title:
--   Filtered reflected triangles at block lengths divisible by $13968$
-- statement:
--   Write $T_N=((|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2})^{\otimes N}$ and let $\chi$ denote the minimum number of stabilizer terms with arbitrary complex coefficients.
--
--   There is a threshold $N_0$ such that, for every multiple $N\ge N_0$ of $13968$, every complex $N$-qubit vector $v$ satisfying
--
--   $$
--   \langle T_N,v\rangle=1,\qquad \|v-T_N\|_2^2\le\frac1{16}
--   $$
--
--   obeys
--
--   $$
--   2^{N/194}\le 2\,\chi(v).
--   $$
--
--   This is the fixed-error estimate from the filtered reflected-triangle construction with its constant loss rounded up to a factor of two. In the draft, the estimate depends on the planar spectral and correlation results and the scored exterior powers theorem of *Arithmetic tensor geometry*. The formal statement includes the obligation to justify those inputs if used.
-- source:
--   Lower bounds on approximate stabilizer rank for T states, unpublished working draft of 15 December 2026, §9.1, equation (21), p. 32, with the normalization of §9.4, p. 35, and the simultaneous error and cost bounds in §§9.5–9.6, pp. 36–37. See Yinchen Liu and Huanyi Zhou, Theorem A, https://hexagonmath.org/2612.01733v1, and OpenAI, Arithmetic tensor geometry, 11 December 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf.

import Definitions.hex_93.hex_34.Def_StabilizerRank
open StabilizerRank
open scoped BigOperators

namespace ApproxStabilizerRank

theorem filtered_triangle_block_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 13968 ∣ N →
    let T : QState N := fun x => ∏ j : Fin N,
        ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
          else (1 : ℂ)) / (Real.sqrt 2 : ℂ))
    ∀ v : QState N, (∑ x, star (T x) * v x) = 1 →
      (∑ x, ‖v x - T x‖ ^ 2) ≤ (1 : ℝ) / 16 →
      (2 : ℝ) ^ ((N : ℝ) / 194) ≤ 2 * (stabRank v : ℝ) := by sorry

end ApproxStabilizerRank
