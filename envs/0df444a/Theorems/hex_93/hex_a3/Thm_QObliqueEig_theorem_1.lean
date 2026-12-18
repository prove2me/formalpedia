-- Prove2me | Theorems.hex_93.hex_a3.Thm_QObliqueEig_theorem_1
-- name    : QObliqueEig.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:40.888196+00:00
-- url     : https://prove2.me/theorems/93a39ce2-01b1-57a2-b6b0-dec950d663e6
-- title:
--   Theorem 1 — closed form of the discrete Fourier transform of the matrix resolvent
-- statement:
--   Let $A$ have no eigenvalue on the unit circle, Riesz projector $\Pi_{\rm in}$ (37), $\Pi_{\rm out}=I-\Pi_{\rm in}$, $A_{\rm in}=A\Pi_{\rm in}$, and $A_{\rm out}^{-1}=(A\Pi_{\rm out}+\Pi_{\rm in})^{-1}\Pi_{\rm out}$. For $0\le m\le n-1$, the matrices $I-A_{\rm in}^n$ and $I-A_{\rm out}^{-n}$ are invertible and
--   $$S_m=\frac1n\sum_{j=0}^{n-1}\omega_n^{jm}(I-\omega_n^{-j}A)^{-1}=A_{\rm in}^m(I-A_{\rm in}^n)^{-1}\Pi_{\rm in}-A_{\rm out}^{m-n}(I-A_{\rm out}^{-n})^{-1}\Pi_{\rm out},$$
--   with $\omega_n=e^{2\pi i/n}$ and $A_{\rm out}^{m-n}=(A_{\rm out}^{-1})^{n-m}$.
--
--   Differences from the source:
--   - encoding: (I − A_in^n)⁻¹ and (I − A_out^{−n})⁻¹ written without comment → their invertibility is stated as two extra conjuncts; reason: so the matrix inverses are genuine (Matrix.inv is 0 on singular matrices); both are invertible under the hypothesis
--   - encoding: A_out^{m−n}, a power of the inverse of A_out on H_out extended by zero → outInv A Π ^ (n − m); reason: same operator (see Lemma 11)
-- source:
--   arXiv:2609.40254v1, Theorem 1, p. 26

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Theorem 1** (Discrete Fourier transform of matrix resolvent; arXiv:2609.40254v1, p. 26).
Let `A` have no eigenvalue on the unit circle, Riesz projector `Π_in` (37), `Π_out = I − Π_in`,
`A_in = AΠ_in`, and let `A_out⁻¹ = (AΠ_out + Π_in)⁻¹Π_out` be the inverse of `A_out` on `H_out`
(extended by zero on `H_in`). For `0 ≤ m ≤ n − 1`, `I − A_in^n` and `I − A_out^{−n}` are invertible and
(75): `S_m = (1/n) Σ_{j<n} ω_n^{jm}(I − ω_n^{−j}A)⁻¹ = A_in^m (I − A_in^n)⁻¹ Π_in − A_out^{m−n}(I − A_out^{−n})⁻¹ Π_out`,
`ω_n = e^{2πi/n}`, with `A_out^{m−n} = (A_out⁻¹)^{n−m}`. -/
theorem theorem_1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n m : ℕ)
    (hm : m < n) :
    IsUnit (1 - (A * rieszCircle A) ^ n) ∧
    IsUnit (1 - outInv A (rieszCircle A) ^ n) ∧
    dftRes A n m =
      (A * rieszCircle A) ^ m * (1 - (A * rieszCircle A) ^ n)⁻¹ * rieszCircle A -
        outInv A (rieszCircle A) ^ (n - m) * (1 - outInv A (rieszCircle A) ^ n)⁻¹ *
          (1 - rieszCircle A) := by sorry

end QObliqueEig
