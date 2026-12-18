-- Prove2me | Theorems.hex_bc.hex_4b.Thm_QObliqueEig_lemma_10
-- name    : QObliqueEig.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:25.29038+00:00
-- url     : https://prove2.me/theorems/bc4b6ec3-17be-57ab-89e0-c48484d1db0a
-- title:
--   Lemma 10 — aliasing identity S_m = Σ_q C_{m+qn}
-- statement:
--   Let $A$ have no eigenvalue on the unit circle and $n\ge1$. For every integer $m$ the series $\sum_{q\in\mathbb Z}C_{m+qn}$ of continuous Fourier coefficients (67) of the resolvent converges (unconditionally, as a sum over $\mathbb Z$) to the discrete Fourier transform $S_m=\frac1n\sum_{j=0}^{n-1}\omega_n^{jm}(I-\omega_n^{-j}A)^{-1}$ (65).
--
--   Differences from the source:
--   - reading: Lemma 10 states no hypothesis on A → A has no eigenvalue on the unit circle; reason: required for C_m (67) to be defined and used in the proof ("analytic on an annulus containing the unit circle", p. 25); standing assumption of Appendix B.2
--   - generalization: m = 0, …, n − 1 (the range of (65)) → every m ∈ ℤ (S_m given by the same formula); reason: the proof never uses the range of m; the source instances are among them
--   - encoding: Σ_{q∈ℤ} with absolute convergence → HasSum over ℤ; reason: the identity with convergence of the series; absolute convergence is the proof's justification
-- source:
--   arXiv:2609.40254v1, Lemma 10, p. 25

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 10** (Aliasing identity; arXiv:2609.40254v1, p. 25). For `A` with no eigenvalue on the
unit circle (standing in Appendix B.2) and `n ≥ 1`, the discrete Fourier transform (65) of the
resolvent and its continuous Fourier coefficients (67) satisfy `S_m = Σ_{q ∈ ℤ} C_{m+qn}` (68), the
series converging (here for every integer `m`; the paper's `m = 0, …, n − 1` are among them). -/
theorem lemma_10 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n : ℕ) (hn : 0 < n)
    (m : ℤ) :
    HasSum (fun q : ℤ => fourierRes A (m + q * n)) (dftRes A n m) := by sorry

end QObliqueEig
