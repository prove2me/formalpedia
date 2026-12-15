-- Prove2me | Theorems.hex_61.hex_a9.Thm_Young_Hybrid_youngBound_iterate_N
-- name    : Young.Hybrid.youngBound_iterate_N
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.573627+00:00
-- url     : https://prove2.me/theorems/61a9c04b-0586-5bf2-8fa2-3cff89b4b2e3
-- title:
--   Iterating Young's Lemma 2.1
-- statement:
--   $m$ applications of Lemma 2.1.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Iterate`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Iterate.lean#L37-L82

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

open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.youngBound_iterate_N {Q T P D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hP : 2 ^ 20 ≤ P) (hD : 0 ≤ D) (m : ℕ) :
    ∀ N : ℝ, 1 ≤ N →
      2 * (Real.log Q + 2 * Real.log (N * (8 * P) ^ m)) + 1 ≤ (P - Real.log k) / 2 →
      (∀ N', N * P ^ m ≤ N' → N' ≤ N * (8 * P) ^ m → YoungBound Θ Q k T N' D) →
      YoungBound Θ Q k T N (4 ^ m * D) := by sorry
