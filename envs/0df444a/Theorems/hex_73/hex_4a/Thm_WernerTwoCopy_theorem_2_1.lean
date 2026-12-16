-- Prove2me | Theorems.hex_73.hex_4a.Thm_WernerTwoCopy_theorem_2_1
-- name    : WernerTwoCopy.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:10.906868+00:00
-- url     : https://prove2.me/theorems/734ab425-0baa-5360-9bec-533b320a4733
-- title:
--   Theorem 2.1 — Costa Rico's criterion: $\varrho(d,\alpha)$ two-copy undistillable $\iff$ the rank-2 partial-trace inequality (3)
-- statement:
--   Let $d\ge2$ and $\alpha\in[-1,0)$. The Werner state $\varrho(d,\alpha)$ is two-copy undistillable if and only if every $C\in M_{d^2}(\mathbb C)$ with $\mathrm{rank}(C)\le2$ satisfies
--
--   $$
--   \|\mathrm{tr}_1(C)\|_F^2+\|\mathrm{tr}_2(C)\|_F^2\le\frac1{|\alpha|}\|C\|_F^2+|\alpha|\,|\mathrm{tr}(C)|^2 .
--   $$
--
--   Here $M_{d^2}(\mathbb C)$ is $M_{d\cdot d}(\mathbb C)$ with the partial traces over the two factors $\mathbb C^d$. The criterion turns the distillability question into a matrix inequality, which Theorem A supplies at $\alpha=-\tfrac12$.
--
--   Differences from the source:
--   - encoding: two copies on $(A_1B_1)\otimes(A_2B_2)$, Schmidt rank across $A_1A_2:B_1B_2$, $\langle\psi|\cdot|\psi\rangle<0$ → pairs of copies indexed by $\mathrm{Fin}\,2\to A\times B$; Schmidt rank = rank of the regrouped coefficient matrix; real part of the expectation $<0$; reason: same tensor product with the copies listed in order; the expectation is real for the Hermitian Werner state
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Theorem 2.1, Eq. (3), p. 2 (quoting Costa Rico, Lett. Math. Phys. 115, 47 (2025), Theorem 1)

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Theorem 2.1** (partial-trace criterion; Costa Rico), arXiv:2607.24309v1, p. 2, Eq. (3). Let
`d ≥ 2` and `α ∈ [−1, 0)`. The Werner state `ϱ(d, α)` is two-copy undistillable if and only if every
`C ∈ M_{d²}(ℂ)` with `rank(C) ≤ 2` satisfies
`‖tr₁ C‖_F² + ‖tr₂ C‖_F² ≤ (1/|α|) ‖C‖_F² + |α| |tr C|²`. -/
theorem theorem_2_1 (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα0 : α < 0) :
    ¬ TwoCopyDistillable (werner d α) ↔
      ∀ C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, C.rank ≤ 2 →
        frobSq (tr1 C) + frobSq (tr2 C) ≤ (1 / |α|) * frobSq C + |α| * ‖C.trace‖ ^ 2 := by sorry

end WernerTwoCopy
