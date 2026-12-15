-- Prove2me | Theorems.hex_7c.hex_e7.Thm_Young_Hybrid_sum_norm_sq_lam1_diag
-- name    : Young.Hybrid.sum_norm_sq_lam1_diag
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:31.767158+00:00
-- url     : https://prove2.me/theorems/7ce78225-eaa8-59de-b478-0dab474c5e9d
-- title:
--   Diagonal term of the orthogonality expansion
-- statement:
--   **The diagonal** $a_1b_2 = a_2b_1$ of the orthogonality expansion is $x = y$, and contributes $\varphi (m) \sum _{(ab, m) = 1} |\alpha _{a,b}|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Orthogonality`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Orthogonality.lean#L122-L144

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_norm_sq_lam1_diag {m : ℕ} (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then
        (if Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ) then
          α x * (starRingEnd ℂ) (α y) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0) else 0) =
      ∑ x ∈ pairs N, if Nat.Coprime (x.1 * x.2) m then ((‖α x‖ ^ 2 : ℝ) : ℂ) else 0 := by sorry
