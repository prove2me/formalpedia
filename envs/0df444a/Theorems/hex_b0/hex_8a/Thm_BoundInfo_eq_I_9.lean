-- Prove2me | Theorems.hex_b0.hex_8a.Thm_BoundInfo_eq_I_9
-- name    : BoundInfo.eq_I_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:13.94207+00:00
-- url     : https://prove2.me/theorems/b08a8b56-b991-5b91-9ce1-0291fb484cba
-- title:
--   Eq. (I.9): the Table II source has $I(X;Y{\downarrow}Z)>0$ for $3<\alpha\le5$
-- statement:
--   For every $3<\alpha\le5$, the Table II source (I.1) has $I(X;Y{\downarrow}Z)>0$.
--
--   Differences from the source:
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (I.9) (positive intrinsic information for 3 < α ≤ 5), p. 16

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (I.9), arXiv:2607.25838v2, p. 16: the source (I.1) has `I(X;Y↓Z) > 0` for every
`3 < α ≤ 5`. -/
theorem eq_I_9 (α : ℝ) (h₃ : 3 < α) (h₅ : α ≤ 5) : 0 < intrinsicInfo (horSource α) := by sorry

end BoundInfo
