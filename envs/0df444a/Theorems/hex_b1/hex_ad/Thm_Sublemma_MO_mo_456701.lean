-- Prove2me | Theorems.hex_b1.hex_ad.Thm_Sublemma_MO_mo_456701
-- name    : Sublemma.MO.mo_456701
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:56.035493+00:00
-- url     : https://prove2.me/theorems/b1ad4585-a591-5687-b30e-cdb1747fc904
-- title:
--   A ratio of partial Bell polynomials at the squares of odd double factorials
-- statement:
--   # A ratio of partial Bell polynomials at the squares of odd double factorials
--
--   The question considers the partial (exponential) Bell polynomials `B_{n,k}(x_1, x_2, ...)` evaluated
--   at `x_1, x_2, x_3, ... = 1, 0, 1, 0, 9, 0, 225, 0, ...`, i.e. `x_{2j+1} = ((2j-1)!!)²` and
--   `x_{2j} = 0` (with `(-1)!! = 1`). It recalls that
--   `B_{ℓ+2m+2,ℓ}(...) / B_{ℓ+2m,ℓ}(...) = (ℓ + 2m)²`
--   holds for `ℓ = 1, 2` (and every `m`), but fails for `ℓ ≥ 3`, and asks for the general ratio.
--
--   This file formalizes the recalled identity for `ℓ = 1` and `ℓ = 2` and every `m` with `0 ≤ m ≤ 12`
--   (a finite range; the identity for all `m`, the failure for `ℓ ≥ 3` and the requested general
--   formula are not formalized). The partial Bell polynomials are defined by the standard recurrence
--   `B_{0,0} = 1`, `B_{n,0} = 0 = B_{0,k}` for `n, k ≥ 1`,
--   `B_{n,k} = ∑_{i=1}^{n} C(n-1, i-1) x_i B_{n-i,k-1}` (Comtet), here specialized to the values `x_i`
--   above. The recurrence is implemented with a fuel parameter (`n + 1` is enough).
--
--   Source: https://mathoverflow.net/questions/456701
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/456701

import Mathlib
import Definitions.hex_15.hex_69.Def_Sublemma_Rem_mo_456701

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_456701 : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
    (B (ℓ + 2 * m + 2) ℓ : ℚ) / (B (ℓ + 2 * m) ℓ : ℚ) = ((ℓ : ℚ) + 2 * m) ^ 2 := by sorry
end Sublemma.MO
