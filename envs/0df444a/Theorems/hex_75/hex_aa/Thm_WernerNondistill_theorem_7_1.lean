-- Prove2me | Theorems.hex_75.hex_aa.Thm_WernerNondistill_theorem_7_1
-- name    : WernerNondistill.theorem_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:17.988303+00:00
-- url     : https://prove2.me/theorems/75aa20db-55f6-5d63-b3de-76cb6b49a535
-- title:
--   Theorem 7.1 — exact two-copy Werner threshold: two-copy undistillable $\iff\alpha\ge-\frac12$; one- and two-copy thresholds coincide
-- statement:
--   For every $d\ge2$ and $\alpha\in[-1,1]$: the Werner state $\rho_\alpha^{(d)}$ is two-copy undistillable if and only if $-\frac12\le\alpha$ ($\le1$); and, equivalently, $\rho^{(d)}_\alpha$ is two-copy distillable if and only if it is one-copy distillable.
--
--   The first conjunct is literally the statement of the open platform goal `WernerTwoCopy.corollary_C`, the second that of `WernerTwoCopy.regions_coincide` (Fraser, Huber, Pozsgay, Vona), with identical binders.
--
--   Differences from the source:
--   - reading: Equivalently, its one-copy and two-copy distillability thresholds coincide → for every d ≥ 2 and α ∈ [−1, 1], two-copy distillable ⇔ one-copy distillable; reason: one-copy distillability is the n = 1 case of the Sec. 1 criterion; equal distillable sets are equal thresholds
--   - encoding: −1/2 ≤ α ≤ 1 for the Werner family −1 ≤ α ≤ 1 → binders −1 ≤ α, α ≤ 1 and the iff with −1/2 ≤ α; reason: α ≤ 1 is the standing range of Eq. (1)
--   - encoding: k-copy distillability: (ρ^Γ)^{⊗k} has a negative expectation on a vector of Schmidt rank at most two → the published WernerTwoCopy.NCopyDistillable (Schmidt rank = rank of the regrouped coefficient matrix, real part of the expectation < 0); reason: the paper's working criterion of Sec. 1; same notion
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 7.1, p. 13

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 7.1, p. 13: "For every `d ≥ 2`, the Werner state `ρ_α` is two-copy undistillable if
and only if `−1/2 ≤ α ≤ 1` (72). Equivalently, its one-copy and two-copy distillability thresholds
coincide."

The first conjunct is literally the statement of the open platform goal `WernerTwoCopy.corollary_C`
and the second that of `WernerTwoCopy.regions_coincide` (Fraser, Huber, Pozsgay, Vona), with identical
binders.
-/

open Matrix
open WernerTwoCopy

namespace WernerNondistill

/-- **Theorem 7.1** (exact two-copy Werner threshold). For `d ≥ 2` and `α ∈ [−1, 1]`: `ρ_α` is
two-copy undistillable iff `−1/2 ≤ α`, and `ρ_α` is two-copy distillable iff it is one-copy
distillable. The conjuncts are the statements of `WernerTwoCopy.corollary_C` and
`WernerTwoCopy.regions_coincide`. -/
theorem theorem_7_1 (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    (¬ TwoCopyDistillable (werner d α) ↔ -1 / 2 ≤ α) ∧
      (TwoCopyDistillable (werner d α) ↔ OneCopyDistillable (werner d α)) := by sorry

end WernerNondistill
