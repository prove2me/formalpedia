-- Prove2me | Theorems.hex_cf.hex_0a.Thm_Young_Hybrid_sum_sum_pairs_dvd_le
-- name    : Young.Hybrid.sum_sum_pairs_dvd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:31.679845+00:00
-- url     : https://prove2.me/theorems/cf0a6541-ba1e-561a-8e83-ddb87bd77308
-- title:
--   Average over primes of pairs with p dividing ab
-- statement:
--   On average over $p \in  Ps$, the part of a sum over pairs with $p \mid  ab$ is small.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoQ`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoQ.lean#L74-L96

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

theorem Young.Hybrid.sum_sum_pairs_dvd_le {N P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (W : ℕ × ℕ → ℝ) (hW : ∀ x, 0 ≤ W x) :
    ∑ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), W x ≤
      Real.log N / Real.log P * ∑ x ∈ pairs N, W x := by sorry
