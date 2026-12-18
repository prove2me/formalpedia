-- Prove2me | Theorems.hex_75.hex_f1.Thm_WernerNondistill_corollary_9_3
-- name    : WernerNondistill.corollary_9_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:24.209435+00:00
-- url     : https://prove2.me/theorems/75f15e07-2987-5aea-b24a-392490c529e5
-- title:
--   Corollary 9.3 — dimension-free $k$-copy interval: $\alpha\ge-\gamma_k\Rightarrow$ $k$-copy undistillable; $\alpha<-\frac12\Rightarrow$ $k$-copy distillable
-- statement:
--   For every $d\ge2$, $k\ge2$ and $\alpha\in[-1,1]$: if $\alpha\ge-\gamma_k$ then $\rho^{(d)}_\alpha$ is $k$-copy undistillable; and if $\alpha<-\frac12$ then $\rho_\alpha^{(d)}$ is $k$-copy distillable.
--
--   Differences from the source:
--   - encoding: k-copy distillability: (ρ^Γ)^{⊗k} has a negative expectation on a vector of Schmidt rank at most two → the published WernerTwoCopy.NCopyDistillable (Schmidt rank = rank of the regrouped coefficient matrix, real part of the expectation < 0); reason: the paper's working criterion of Sec. 1; same notion
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 9.3, p. 17

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 9.3, p. 17: "(Dimension-free k-copy interval). For every `d ≥ 2`, every `k ≥ 2`, and
every `α ∈ [−1, 1]`, `α ≥ −γ_k ⟹ ρ^(d)_α is k-copy undistillable` (92). On the other hand, `ρ^(d)_α`
is k-copy distillable whenever `α < −1/2`."
-/

open Matrix
open WernerTwoCopy

namespace WernerNondistill

/-- **Corollary 9.3.** For `d ≥ 2`, `k ≥ 2`, `α ∈ [−1, 1]`: if `α ≥ −γ_k` then `ρ^(d)_α` is not
`k`-copy distillable, and if `α < −1/2` it is `k`-copy distillable. -/
theorem corollary_9_3 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : -1 ≤ α)
    (hα2 : α ≤ 1) :
    (-gamma k ≤ α → ¬ NCopyDistillable (werner d α) k) ∧
      (α < -1 / 2 → NCopyDistillable (werner d α) k) := by sorry

end WernerNondistill
