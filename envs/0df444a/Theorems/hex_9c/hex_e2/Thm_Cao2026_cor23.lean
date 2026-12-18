-- Prove2me | Theorems.hex_9c.hex_e2.Thm_Cao2026_cor23
-- name    : Cao2026.cor23
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:27.018388+00:00
-- url     : https://prove2.me/theorems/9ce2a129-6a7f-5441-8334-ec9a3f099881
-- title:
--   Corollary 2.3: separation in every even dimension
-- statement:
--   For every $r\ge0$ some $(4+2r)$-tuple is in $\mathrm{RDIEP}_{4+2r}$ but not in $\mathrm{SDIEP}_{4+2r}$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Corollary 2.3

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem cor23 (r : ℕ) : ∃ Λ : Fin (4 + 2 * r) → ℝ, Λ ∈ RDIEP (4 + 2 * r) ∧ Λ ∉ SDIEP (4 + 2 * r) := by sorry

end Cao2026
