-- Prove2me | Theorems.hex_c5.hex_81.Thm_DaviesMFHeis_lemma_B_4
-- name    : DaviesMFHeis.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:43.047561+00:00
-- url     : https://prove2.me/theorems/c581eae7-aee1-5eb0-9e6b-88f16b014f16
-- title:
--   Lemma B.4 — the Pauli twirl $\mathcal T$ is an intertwiner for $SU(2)\times S_n$
-- statement:
--   **Lemma B.4.** Let $\mathcal T(X)=\sum_{i=1}^n\sum_{\alpha}S^\alpha_iXS^\alpha_i$ be the Pauli twirl on $n$ qubits, $S^\alpha_i=\sigma^\alpha_i/2$. For every $U\in SU(2)$, every permutation $\sigma\in S_n$ and every $X$,
--
--   $$\mathcal T\big((U^{\otimes n}\sigma)X(U^{\otimes n}\sigma)^{-1}\big)=(U^{\otimes n}\sigma)\,\mathcal T(X)\,(U^{\otimes n}\sigma)^{-1}.$$
--
--   Combined with Proposition B.2 it gives Theorem 3.1.
--
--   Differences from the source:
--   - encoding: (U^{⊗n}σ) X (U^{⊗n}σ)^{−1} → MFHeisGibbs.Delta U σ X = (U^{⊗n}σ) X (U^{⊗n}σ)†; reason: U^{⊗n}σ is unitary, so its inverse is its adjoint
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma B.4, p. 32

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma B.4** (p. 32). The Pauli twirl `T` is an intertwiner for `SU(2) × S_n`:
`T(Δ_{U,σ}(X)) = Δ_{U,σ}(T(X))`, `Δ_{U,σ}(X) = (U^{⊗n}σ) X (U^{⊗n}σ)^{−1}`. -/
theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta (U : Matrix Bool Bool ℂ) σ X) =
      Delta (U : Matrix Bool Bool ℂ) σ (pauliTwirl n X) := by sorry

end DaviesMFHeis
