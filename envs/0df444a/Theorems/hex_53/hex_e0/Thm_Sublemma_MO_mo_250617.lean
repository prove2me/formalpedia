-- Prove2me | Theorems.hex_53.hex_e0.Thm_Sublemma_MO_mo_250617
-- name    : Sublemma.MO.mo_250617
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:35.189332+00:00
-- url     : https://prove2.me/theorems/53e0f4fa-3d98-58fd-8a65-2faa63e59ee3
-- title:
--   Polya-type identity for the number of cycles of permutations, small `k`
-- statement:
--   # Polya-type identity for the number of cycles of permutations, small `k`
--
--   The question states that a specialization of Polya's enumeration theorem gives
--   `(1/k!) * sum_{pi in S_k} n^(cyc pi) = C(n+k-1, k)`, where `cyc pi` is the number of cycles of `pi`.
--
--   This file formalizes that stated identity, multiplied out to avoid division, for the finite range
--   `1 <= k <= 5` and all natural numbers `n`. It does not address the closed-form question about the
--   three-factor sum with the cyclic permutation `xi`.
--
--   Source: https://mathoverflow.net/questions/250617
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   Formalization notes:
--   * `cyc pi` counts all cycles including fixed points: the nontrivial cycles
--     (`Equiv.Perm.cycleType`) plus the fixed points.
--   * Control: for `k = 2`, `cyc` is `2` on the identity and `1` on the swap, so the sum is `n^2 + n`,
--     and `2! * C(n+1, 2) = n (n+1)`.
-- source:
--   https://mathoverflow.net/questions/250617

import Mathlib
import Definitions.hex_c8.hex_ff.Def_Sublemma_Rem_mo_250617

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_250617 : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ n : ℕ,
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k := by sorry
end Sublemma.MO
