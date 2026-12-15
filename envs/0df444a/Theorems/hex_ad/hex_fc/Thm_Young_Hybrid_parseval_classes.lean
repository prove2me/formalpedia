-- Prove2me | Theorems.hex_ad.hex_fc.Thm_Young_Hybrid_parseval_classes
-- name    : Young.Hybrid.parseval_classes
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.88743+00:00
-- url     : https://prove2.me/theorems/adfcaedb-0bbf-567d-a8ec-5677d41e509b
-- title:
--   Parseval on Z/kZ for residue classes
-- statement:
--   Parseval on $ZMod k$, in the form used below: $k \sum _{j mod k} |\sum _{c_n ≡ j} x_n|^2 = \sum _{s < k} |\sum _n x_n e(-c_n s / k)|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Discrete`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean#L164-L185

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

open Finset ElliottHalberstam
open Young
open Young.Hybrid
variable {k : ℕ} [NeZero k]

theorem Young.Hybrid.parseval_classes (t : Finset ℕ) (x : ℕ → ℂ) (c : ℕ → ℤ) :
    (k : ℝ) * ∑ j : ZMod k, ‖∑ n ∈ t with ((c n : ℤ) : ZMod k) = j, x n‖ ^ 2 =
      ∑ s ∈ range k, ‖∑ n ∈ t, x n * eC ((c n : ℝ) * (-(s : ℝ) / k))‖ ^ 2 := by sorry
