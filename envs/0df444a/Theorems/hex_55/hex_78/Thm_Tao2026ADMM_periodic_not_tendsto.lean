-- Prove2me | Theorems.hex_55.hex_78.Thm_Tao2026ADMM_periodic_not_tendsto
-- name    : Tao2026ADMM.periodic_not_tendsto
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:47.187472+00:00
-- url     : https://prove2.me/theorems/55787a06-f6cf-5cbd-a097-6d269e70bef6
-- title:
--   An orbit of exact period N >= 2 does not converge
-- statement:
--   In a Hausdorff space, a sequence of exact period N > 1 has no limit.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Proof of Theorem 2.1 (iii)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem periodic_not_tendsto {α : Type*} [TopologicalSpace α] [T2Space α] {N : ℕ} (hN : 1 < N)
    (s : ℕ → α) (hs : IsExactPeriod N s) : ¬ ∃ L, Tendsto s atTop (𝓝 L) := by
  sorry

end Tao2026ADMM
