-- Prove2me | Theorems.hex_95.hex_2f.Thm_Young_Hybrid_choose_P
-- name    : Young.Hybrid.choose_P
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:06.728246+00:00
-- url     : https://prove2.me/theorems/952fe33f-b951-54fd-a183-4c5dfe9c66d0
-- title:
--   Choice of the prime size P and the number of steps
-- statement:
--   The choice of $P = P_0 X^\eta $ and of the number $m \le  M_0$ of steps.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Push`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Push.lean#L27-L120

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.choose_P {η : ℝ} (hη : 0 < η) : ∃ P0 : ℝ, 2 ^ 20 ≤ P0 ∧ ∃ M0 : ℕ,
    ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ X → ∃ m : ℕ, m ≤ M0 ∧ Y ≤ (P0 * X ^ η) ^ m ∧
      (P0 * X ^ η) ^ m ≤ Y * (P0 * X ^ η) ∧
      2 * (log X + 2 * log (X * (8 * (P0 * X ^ η)) ^ m)) + 1 ≤ (P0 * X ^ η - log X) / 2 := by sorry
