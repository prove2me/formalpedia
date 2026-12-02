-- Prove2me | Theorems.hex_6c.hex_cf.Thm_OAI_LinearAlgebra_FiniteFourier_fourierComplexity_upper
-- name    : OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T23:46:02.393124+00:00
-- url     : https://prove2.me/theorems/6ccf7cc7-5850-54f0-bc9b-3ab4ee97a71d
-- title:
--   Theorem 1.1, upper bound: a finite abelian Fourier transform and its inverse in O_ε(N(1 + log N)^{1/2+ε}) gates
-- statement:
--   The upper half of the paper's main theorem for a single transform. The paper (p. 1): "**Theorem 1.1** (The Fourier exponent). *Let $G_1,\ldots,G_J$ be finite abelian groups of common order $N \ge 2$, where $J \ge 1$. Suppose $N$ is invertible in $K$ and $K$ contains a primitive root of unity of order $\exp(G_j)$ for each $j$. Let $T$ be the direct sum of their Fourier transforms, choosing the forward or inverse transform independently in each block. For an absolute $c > 0$ and a constant $C_\epsilon$ depending only on $\epsilon > 0$,*
--   $$c\,JN\sqrt{\log N} \;\le\; C_K(T) \;\le\; C_\epsilon\, JN(1+\log N)^{1/2+\epsilon}."$$
--
--   **The statement.** For every $\varepsilon > 0$ there is $C > 0$ such that for every finite abelian group $G$ (in universe `u`) and every field $K$ (in universe `v`) with $|G|$ nonzero in $K$ and a primitive root of unity of order $\exp(G)$ in $K$, and $N = |G| \ge 2$: both the Fourier matrix of $G$ over $K$ (rows the characters $G \to K^\times$, entries $\chi(g)$) and its normalized inverse (entries $|G|^{-1}\chi(-g)$) have binary linear circuit complexity at most $C\,N\,(1 + \log_2 N)^{1/2+\varepsilon}$.
--
--   **Formalization note.** This is the case $J = 1$ of the upper bound, for both directions at once. The batched upper bound follows from it by adding the blocks' circuits (OpenAI's `batchFourier_upper`, part of the carved proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`). The statement is OpenAI's, verbatim.
--
--   **Status and route.** Published Open as a leaf of a reduction. OpenAI's Lean proof (`CompanionUpper.lean`: integer convolution and shear circuits, geometric grids, cyclic bounds; the paper's Theorem 8.1) reaches its Jacobsthal and Siegel number-theory development and the foreign packages PrimeNumberTheoremAnd and StrongPNT (the paper chooses its auxiliary transform lengths from primes in $[t, t^2]$ "by the prime number theorem", p. 37). That closure is about 730 modules and is not ported here. The carved proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity` imports this statement.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms, OpenAI Math Release preprint, November 24, 2026 (result families 130 and 379), Theorem 1.1 (upper bound), p. 1, proved in Section 8 (Theorem 8.1, pp. 36-38), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CompanionUpper.lean (declaration OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper); Apache License 2.0

import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

theorem fourierComplexity_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      let N : ℝ := Fintype.card G
      let U := C * N * (1 + Real.logb 2 N) ^ ((1 : ℝ)/2 + ε)
      (complexity (fourierMatrix G K) : ℝ) ≤ U ∧
        (complexity (inverseFourierMatrix G K) : ℝ) ≤ U := by
  sorry

end FiniteFourier
end LinearAlgebra
end OAI
end
