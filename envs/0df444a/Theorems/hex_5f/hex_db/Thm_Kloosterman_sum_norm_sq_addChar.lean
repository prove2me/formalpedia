-- Prove2me | Theorems.hex_5f.hex_db.Thm_Kloosterman_sum_norm_sq_addChar
-- name    : Kloosterman.sum_norm_sq_addChar
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:48.02316+00:00
-- url     : https://prove2.me/theorems/5fdbfacb-010a-59db-8507-a6281565c969
-- title:
--   Parseval in two variables
-- statement:
--   **Parseval in two variables.** For points `(u s, w s)` of `(ℤ/q)²`, `∑_{a, b} |∑_s e((a u_s + b w_s)/q)|² = q² · #{(s, t) : u_s = u_t and w_s = w_t}`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L30-L60

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.sum_norm_sq_addChar {ι : Type*} [Fintype ι] (u w : ι → ZMod q) :
    ∑ ab : ZMod q × ZMod q, ‖∑ s, ZMod.stdAddChar (ab.1 * u s + ab.2 * w s)‖ ^ 2 =
      (q : ℝ) ^ 2 * (univ.filter fun st : ι × ι ↦ u st.1 = u st.2 ∧ w st.1 = w st.2).card := by sorry
