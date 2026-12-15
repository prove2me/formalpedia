-- Prove2me | Theorems.hex_7e.hex_1a.Thm_Young_Hybrid_youngBound_of_mul_prime_Q
-- name    : Young.Hybrid.youngBound_of_mul_prime_Q
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:04.616846+00:00
-- url     : https://prove2.me/theorems/7e1a7da5-05a9-58be-bfed-9f995f59a21b
-- title:
--   Young's Lemma 2.2: monotonicity in Q
-- statement:
--   **Young's Lemma 2.2** (monotonicity in $Q$), in the form used by the bootstrap.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoQ`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoQ.lean#L246-L325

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

theorem Young.Hybrid.youngBound_of_mul_prime_Q {Q T N P D : ℝ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hP : 2 < P) (Ps : Finset ℕ) (hne : Ps.Nonempty) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (hcard : 2 * (Real.log N + 2 * Real.log Q) ≤ Ps.card * Real.log P) (hD : 0 ≤ D)
    (hb : ∀ p ∈ Ps, YoungBound Θ (Q * p) k T N D) : YoungBound Θ Q k T N (4 * D) := by sorry
