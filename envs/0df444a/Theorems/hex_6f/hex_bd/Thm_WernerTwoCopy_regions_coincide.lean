-- Prove2me | Theorems.hex_6f.hex_bd.Thm_WernerTwoCopy_regions_coincide
-- name    : WernerTwoCopy.regions_coincide
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:10.197954+00:00
-- url     : https://prove2.me/theorems/6fbde5cd-0e5a-5276-af26-ff89cf67c258
-- title:
--   Section 9 — the one- and two-copy distillability regions of $\varrho(d,\alpha)$ coincide
-- statement:
--   For every $d\ge2$ and every $\alpha\in[-1,1]$, the Werner state $\varrho(d,\alpha)$ is two-copy distillable if and only if it is one-copy distillable:
--
--   $$
--   \varrho(d,\alpha)\ \text{two-copy distillable}\iff\varrho(d,\alpha)\ \text{one-copy distillable}.
--   $$
--
--   Both regions are $\alpha<-\tfrac12$; taking a second copy does not enlarge the set of distillable Werner states.
--
--   Differences from the source:
--   - reading: "one-copy distillable" (not defined in the paper) → the Section 1.2 definition with one copy: some $\psi\in\mathbb C^d\otimes\mathbb C^d$ of Schmidt rank at most two with $\langle\psi|\varrho^{T_B}|\psi\rangle<0$; reason: the standard notion of the cited references [2, 5]; it is the $n=1$ case of the paper's own definition
--   - reading: "the one and two-copy distillability regions of $\varrho(d,\alpha)$ coincide" → for every $d\ge2$ and $\alpha\in[-1,1]$; reason: the sentence concludes Corollary C, stated for $d\ge2$ and the Werner range of Eq. (2)
--   - encoding: two copies on $(A_1B_1)\otimes(A_2B_2)$, Schmidt rank across $A_1A_2:B_1B_2$, $\langle\psi|\cdot|\psi\rangle<0$ → pairs of copies indexed by $\mathrm{Fin}\,2\to A\times B$; Schmidt rank = rank of the regrouped coefficient matrix; real part of the expectation $<0$; reason: same tensor product with the copies listed in order; the expectation is real for the Hermitian Werner state
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 9, last sentence, p. 12 (also abstract, p. 1)

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **One- and two-copy distillability regions coincide** (Section 9), arXiv:2607.24309v1, p. 12.
For every `d ≥ 2` and `α ∈ [−1, 1]`, `ϱ(d, α)` is two-copy distillable if and only if it is one-copy
distillable. -/
theorem regions_coincide (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    TwoCopyDistillable (werner d α) ↔ OneCopyDistillable (werner d α) := by sorry

end WernerTwoCopy
