-- Prove2me | Theorems.hex_cd.hex_23.Thm_Sublemma_MO_mo_182948
-- name    : Sublemma.MO.mo_182948
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:00.87423+00:00
-- url     : https://prove2.me/theorems/cd23904c-2070-51e4-90ad-1c2b20793c38
-- title:
--   A change of value in a Boolean sequence
-- statement:
--   If a Boolean sequence takes both values among indices $0,\ldots,n$, then $f(k)\ne f(k+1)$ for some $k<n$.
-- source:
--   https://mathoverflow.net/questions/182948

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_182948 : ∀ n : ℕ, ∀ f : ℕ → Bool,
    (∃ i ≤ n, f i = true) → (∃ j ≤ n, f j = false) →
    ∃ k < n, f k ≠ f (k + 1) := by sorry
end Sublemma.MO
