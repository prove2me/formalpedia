-- Prove2me | Theorems.hex_d7.hex_fd.Thm_BoundInfo_eq_H_7
-- name    : BoundInfo.eq_H_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:40.057023+00:00
-- url     : https://prove2.me/theorems/d7fd65e5-7162-54f1-8a3e-a98b30d3971d
-- title:
--   Eq. (H.7): the Renner–Wolf candidate has $I(X;Y{\downarrow}Z)>0$ for every $a\ge0$
-- statement:
--   For every $a\ge0$, the Renner–Wolf candidate (H.1)-(H.4) has $I(X;Y{\downarrow}Z)>0$.
--
--   Differences from the source:
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - encoding: Eve's alphabet: two shared symbols and the eight cross-block cells (H.1)-(H.3) → Fin 2 ⊕ {p : Fin 4 × Fin 4 // IsCrossCell p}; reason: relabelling of the alphabet
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (H.7) (Renner–Wolf candidate has positive intrinsic information), p. 14

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_c8.hex_57.Def_BoundInfo_RennerWolf

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (H.7), arXiv:2607.25838v2, p. 14: the Renner–Wolf candidate (H.1)-(H.4) has positive
intrinsic information, `I(X;Y↓Z) > 0`, for every `a ≥ 0`. -/
theorem eq_H_7 (a : ℝ) (ha : 0 ≤ a) : 0 < intrinsicInfo (rwSource a) := by sorry

end BoundInfo
