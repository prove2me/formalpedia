-- Prove2me | Theorems.hex_4b.hex_4f.Thm_Hsu2026_secD_nonergodic
-- name    : Hsu2026.secD_nonergodic
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:38:37.306351+00:00
-- url     : https://prove2.me/theorems/4b4f19c5-4da1-5016-993f-4cd7bdb40ae2
-- title:
--   Section III-D: overlap alone does not give ergodicity
-- statement:
--   The two-state chain with both rows [f(x), 1 - f(x)], f(x) = x - (x - 1/4)(x - 1/2)(x - 3/4), is continuous with all entries at least 3/32, its image is cross-Sarymsakov, every two rows have common mass at least 3/16, and yet [1/4, 3/4], [1/2, 1/2] and [3/4, 1/4] are three distinct invariant distributions.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Section III-D

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem secD_nonergodic :
    (∀ μ, IsProbRow μ → IsStochastic (secDChain μ) ∧ ∀ i j, 3 / 32 ≤ secDChain μ i j) ∧
    Continuous secDChain ∧
    IsCrossSarymsakov (secDChain '' {μ | IsProbRow μ}) ∧
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      3 / 16 ≤ overlap (secDChain μ i) (secDChain ν j)) ∧
    (IsProbRow ![1 / 4, 3 / 4] ∧ chainMap secDChain ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4]) ∧
    (IsProbRow ![1 / 2, 1 / 2] ∧ chainMap secDChain ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2]) ∧
    (IsProbRow ![3 / 4, 1 / 4] ∧ chainMap secDChain ![3 / 4, 1 / 4] = ![3 / 4, 1 / 4]) ∧
    (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![1 / 2, 1 / 2] ∧ (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] := by sorry

end Hsu2026
