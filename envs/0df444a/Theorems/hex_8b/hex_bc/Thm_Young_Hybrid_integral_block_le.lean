-- Prove2me | Theorems.hex_8b.hex_bc.Thm_Young_Hybrid_integral_block_le
-- name    : Young.Hybrid.integral_block_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:18.713132+00:00
-- url     : https://prove2.me/theorems/8bbcc6bb-c8bb-5aad-a08c-5d37de9280e2
-- title:
--   Bound for one block of the t-integral
-- statement:
--   One block: $\int _{T'/2}^{T'} famG(t + c) dt \le  D \|\gamma \|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ShiftT`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ShiftT.lean#L66-L86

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

theorem Young.Hybrid.integral_block_le {Q : ℝ} {k : ℕ} {T' N D : ℝ} (hT' : 0 < T')
    (h : YoungBound Θ Q k T' N D) (γ : ℕ × ℕ → ℂ) (c : ℝ) :
    ∫ t in (T' / 2)..T', famG Θ Q k N γ (t + c) ≤ D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by sorry
