-- Prove2me | Theorems.hex_69.hex_9e.Thm_Ning2026AFK_thm4_iii_i
-- name    : Ning2026AFK.thm4_iii_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:18:14.55416+00:00
-- url     : https://prove2.me/theorems/699e378d-6f7f-513c-9d55-c487a02ab241
-- title:
--   Theorem 4, (iii) ⇒ (i)
-- statement:
--   For $k\ge3$, Conjecture 1 for simple bipartite graphs implies $D(\mathbb Z_k^r)=r(k-1)+1$ for all $r\ge1$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Proof of Theorem 4

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm4_iii_i (k : ℕ) (hk : 3 ≤ k) (h : AFKBip k) :
    ∀ r : ℕ, 1 ≤ r → davenport k r = r * (k - 1) + 1 := by sorry

end Ning2026AFK
