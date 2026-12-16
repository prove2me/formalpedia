-- Prove2me | Theorems.hex_4a.hex_b3.Thm_WernerTwoCopy_corollary_B
-- name    : WernerTwoCopy.corollary_B
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:50.111687+00:00
-- url     : https://prove2.me/theorems/4ab32fd7-4a9e-572c-8cdf-bda9c8a208b3
-- title:
--   Corollary B — the two-ququart Werner state $\varrho(4,-\tfrac12)$ is not two-copy distillable
-- statement:
--   The two-ququart Werner state
--
--   $$
--   \varrho\big(4,-\tfrac12\big)=\frac{I_{16}-\tfrac12F}{16-2}
--   $$
--
--   is not two-copy distillable. This answers Problem 5 of Horodecki, Rudnicki and Życzkowski, *Five Open Problems in Quantum Information Theory*, in the negative.
--
--   Differences from the source:
--   - encoding: two copies on $(A_1B_1)\otimes(A_2B_2)$, Schmidt rank across $A_1A_2:B_1B_2$, $\langle\psi|\cdot|\psi\rangle<0$ → pairs of copies indexed by $\mathrm{Fin}\,2\to A\times B$; Schmidt rank = rank of the regrouped coefficient matrix; real part of the expectation $<0$; reason: same tensor product with the copies listed in order; the expectation is real for the Hermitian Werner state
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Corollary B, p. 3 (restated p. 11)

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Corollary B**, arXiv:2607.24309v1, p. 3. The two-ququart Werner state `ϱ(4, −1/2)` is not
two-copy distillable. -/
theorem corollary_B : ¬ TwoCopyDistillable (werner 4 (-1 / 2)) := by sorry

end WernerTwoCopy
