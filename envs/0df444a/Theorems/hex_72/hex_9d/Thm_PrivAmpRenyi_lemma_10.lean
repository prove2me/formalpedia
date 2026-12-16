-- Prove2me | Theorems.hex_72.hex_9d.Thm_PrivAmpRenyi_lemma_10
-- name    : PrivAmpRenyi.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:59.342907+00:00
-- url     : https://prove2.me/theorems/729dfe43-44cb-52cd-87ba-0be232385bf1
-- title:
--   Lemma 10 — trace non-increasing CP maps do not increase the trace norm of a normal operator
-- statement:
--   **Lemma 10.** Let $\mathcal N_{A\to B}$ be a trace non-increasing, completely positive map, and let $M\in\mathrm N(A)$ be a normal operator. Then
--
--   $$
--   \|\mathcal N(M)\|_1\le\|M\|_1 .
--   $$
--
--   Here $\|X\|_1=\operatorname{Tr}[(X^\dagger X)^{1/2}]$ is the Schatten 1-norm (Definition 2), complete positivity means that $\mathcal N\otimes\mathrm{id}_k$ is positive for every $k$, and $M$ is only assumed normal (its eigenvalues may be complex); it need not be Hermitian or positive.
--
--   Differences from the source: none.
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Lemma 10, p. 14

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels

open Matrix
open scoped ComplexOrder ENNReal

namespace PrivAmpRenyi

/-- **Lemma 10** (Dupuis, arXiv:2105.05342v2, Lemma 10, p. 14). Let `N_{A→B}` be a trace
non-increasing, completely positive map, and let `M ∈ N(A)` be a normal operator. Then
`‖N(M)‖₁ ≤ ‖M‖₁`.

`‖·‖₁` is the Schatten 1-norm `Tr[(X†X)^{1/2}]` (`WHMultiplicativity.schattenNorm 1`); complete
positivity is positivity of `N ⊗ id_k` for every `k`; `M` is only normal (complex eigenvalues). -/
theorem lemma_10 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hCP : IsCompletelyPositive N)
    (hTN : IsTraceNonincreasing N) (M : Matrix A A ℂ) (hM : IsNormal M) :
    WHMultiplicativity.schattenNorm 1 (N M) ≤ WHMultiplicativity.schattenNorm 1 M := by sorry

end PrivAmpRenyi
