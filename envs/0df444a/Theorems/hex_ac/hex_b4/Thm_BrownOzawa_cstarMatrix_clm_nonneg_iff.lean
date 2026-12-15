-- Prove2me | Theorems.hex_ac.hex_b4.Thm_BrownOzawa_cstarMatrix_clm_nonneg_iff
-- name    : BrownOzawa.cstarMatrix_clm_nonneg_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T11:12:18.363888+00:00
-- url     : https://prove2.me/theorems/acb4f3bb-b787-5cb9-9c6f-dc8eaf37f3e2
-- title:
--   Positivity of operator matrices in $M_n(\mathbb B(H))$ is tested on vectors of $H^n$
-- statement:
--   Let $H$ be a complex Hilbert space and $T=[T_{pq}]\in M_n(\mathbb B(H))$. Then $T\ge0$ in the C$^*$-algebra $M_n(\mathbb B(H))$ if and only if
--   $$\sum_{p,q=1}^n\langle\xi_p,T_{pq}\xi_q\rangle\ge0\qquad\text{for all }\xi_1,\dots,\xi_n\in H.$$
--
--   **Formalization Note** $M_n(\mathbb B(H))$ is `CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)` with its C$^*$-algebra order; positivity in $\mathbb C$ is `ComplexOrder`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Section 1.6 (used in the proof of Theorem 1.6.1). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_fe.hex_6d.Def_BrownOzawa_BlockOperator
import Mathlib

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BrownOzawa.cstarMatrix_clm_nonneg_iff {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    0 ≤ T ↔ ∀ ξ : Fin n → H, 0 ≤ ∑ p, ∑ q, ⟪ξ p, T p q (ξ q)⟫_ℂ := by sorry
