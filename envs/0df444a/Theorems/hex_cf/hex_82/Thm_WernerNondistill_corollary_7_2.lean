-- Prove2me | Theorems.hex_cf.hex_82.Thm_WernerNondistill_corollary_7_2
-- name    : WernerNondistill.corollary_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:17.434602+00:00
-- url     : https://prove2.me/theorems/cf82d278-0e0c-5f5e-9729-0e17eb8fe362
-- title:
--   Corollary 7.2 — for $d\ge3$, $-\frac12\le\alpha<-\frac1d$: $\rho_\alpha$ is NPT and neither one- nor two-copy distillable
-- statement:
--   For $d\ge3$ and $-\frac12\le\alpha<-\frac1d$, the Werner state $\rho_\alpha^{(d)}$ is NPT ($\rho_\alpha^\Gamma\not\succeq0$), not two-copy distillable and not one-copy distillable; so if it is distillable at all, at least three copies are required.
--
--   Differences from the source:
--   - reading: If it is distillable at all, at least three copies are required → neither one-copy nor two-copy distillable; reason: the copy-count notion of the Sec. 1 criterion with n = 1, 2
--   - encoding: k-copy distillability: (ρ^Γ)^{⊗k} has a negative expectation on a vector of Schmidt rank at most two → the published WernerTwoCopy.NCopyDistillable (Schmidt rank = rank of the regrouped coefficient matrix, real part of the expectation < 0); reason: the paper's working criterion of Sec. 1; same notion
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 7.2, p. 14

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 7.2, p. 14: "For `d ≥ 3` and `−1/2 ≤ α < −1/d`, the Werner state `ρ_α` is NPT and
two-copy undistillable. If it is distillable at all, at least three copies are required."

"At least three copies are required" is read as: neither one-copy nor two-copy distillable.
-/

open Matrix
open scoped ComplexOrder
open WernerTwoCopy

namespace WernerNondistill

/-- **Corollary 7.2.** For `d ≥ 3` and `−1/2 ≤ α < −1/d`, `ρ_α` is NPT, not two-copy distillable and
not one-copy distillable (so at least three copies are required). -/
theorem corollary_7_2 (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα1 : -1 / 2 ≤ α) (hα2 : α < -1 / (d : ℝ)) :
    ¬ (partialTransposeB (werner d α)).PosSemidef ∧ ¬ TwoCopyDistillable (werner d α) ∧
      ¬ OneCopyDistillable (werner d α) := by sorry

end WernerNondistill
