-- Prove2me | Theorems.hex_da.hex_69.Thm_BoundInfo_eq_E_9
-- name    : BoundInfo.eq_E_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:39.074193+00:00
-- url     : https://prove2.me/theorems/da691f17-8602-56bc-99e3-5cb6f82e2f4a
-- title:
--   Eq. (E.9): the Table I source has $I(X;Y{\downarrow}Z)>0$
-- statement:
--   The Table I source has strictly positive intrinsic information, $I(X;Y{\downarrow}Z)>0$.
--
--   Differences from the source:
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (E.9) (positive intrinsic information), p. 12

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (E.9), arXiv:2607.25838v2, p. 12: the Table I source has positive intrinsic information,
`I(X;Y↓Z) > 0`. -/
theorem eq_E_9 : 0 < intrinsicInfo tableI := by sorry

end BoundInfo
