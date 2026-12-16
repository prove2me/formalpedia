-- Prove2me | Theorems.hex_58.hex_a4.Thm_WernerTwoCopy_corollary_C
-- name    : WernerTwoCopy.corollary_C
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:53.7586+00:00
-- url     : https://prove2.me/theorems/58a494f3-ecff-5c88-adb4-1e1149c662b3
-- title:
--   Corollary C — for $d\ge2$, $\varrho(d,\alpha)$ is two-copy undistillable iff $\alpha\ge-\tfrac12$
-- statement:
--   For every $d\ge2$ and every $\alpha\in[-1,1]$, the Werner state $\varrho(d,\alpha)$ is two-copy undistillable if and only if
--
--   $$
--   \alpha\ge-\tfrac12 .
--   $$
--
--   Both directions are claimed: for $\alpha\ge-\tfrac12$ no two-copy distillation witness exists, and for $\alpha<-\tfrac12$ one does. This settles which Werner states are two-copy distillable (Problem 1.2 of the paper).
--
--   Differences from the source:
--   - reading: "the Werner state $\varrho(d,\alpha)$" with no range printed in the corollary → $\alpha\in[-1,1]$; reason: Eq. (2) defines Werner states for $\alpha\in[-1,1]$, the range on which $\varrho(d,\alpha)$ is a state
--   - encoding: two copies on $(A_1B_1)\otimes(A_2B_2)$, Schmidt rank across $A_1A_2:B_1B_2$, $\langle\psi|\cdot|\psi\rangle<0$ → pairs of copies indexed by $\mathrm{Fin}\,2\to A\times B$; Schmidt rank = rank of the regrouped coefficient matrix; real part of the expectation $<0$; reason: same tensor product with the copies listed in order; the expectation is real for the Hermitian Werner state
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Corollary C, p. 3 (restated p. 11)

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Corollary C**, arXiv:2607.24309v1, p. 3. For every `d ≥ 2`, the Werner state `ϱ(d, α)`
(`α ∈ [−1, 1]`) is two-copy undistillable if and only if `α ≥ −1/2`. -/
theorem corollary_C (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    ¬ TwoCopyDistillable (werner d α) ↔ -1 / 2 ≤ α := by sorry

end WernerTwoCopy
