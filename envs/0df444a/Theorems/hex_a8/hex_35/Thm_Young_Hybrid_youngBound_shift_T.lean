-- Prove2me | Theorems.hex_a8.hex_35.Thm_Young_Hybrid_youngBound_shift_T
-- name    : Young.Hybrid.youngBound_shift_T
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:15.66469+00:00
-- url     : https://prove2.me/theorems/a83512cb-78b6-5bc6-a7b4-27fd3be976af
-- title:
--   Lemma T: changing T in Young's bound
-- statement:
--   **Lemma T.** $\Delta _\Theta (Q, k, T, N) \le  4 (T/T') \Delta _\Theta (Q, k, T', N)$ for $0 < T' \le  T$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ShiftT`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ShiftT.lean#L119-L166

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.youngBound_shift_T {Q : ℝ} {k : ℕ} {T T' N D : ℝ} (hT' : 0 < T') (hTT : T' ≤ T)
    (hD : 0 ≤ D) (h : YoungBound Θ Q k T' N D) : YoungBound Θ Q k T N (4 * (T / T') * D) := by sorry
