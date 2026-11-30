-- Prove2me | Theorems.hex_9d.hex_17.Thm_QuantumOnePCA369_PauliPCA_psd_loewner_opnorm_mono
-- name    : QuantumOnePCA369.PauliPCA.psd_loewner_opnorm_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:55.760222+00:00
-- url     : https://prove2.me/theorems/9d17a91d-5723-4988-a227-22639b616f54
-- title:
--   $0\preceq A\preceq B\Rightarrow\|A\|_\infty\le\|B\|_\infty$
-- statement:
--   Let $A$ and $B$ be $N\times N$ complex matrices with $0\preceq A\preceq B$, i.e. $A\succeq0$ and $B-A\succeq0$. Then $B\succeq0$ and
--
--   $$\|A\|_\infty\le\|B\|_\infty .$$
--
--   The operator norm is monotone on positive semidefinite matrices in the Loewner order. In the proof of Lemma 3.2 (Lepskii's method) the clipped second moment satisfies $0\preceq\mathbb E\,\mathrm{clip}_\mu(X)^2\preceq\mathbb EX^2$ (`clip_sq_loewner`), and this lemma turns that into $\|\mathbb E\,\mathrm{clip}_\mu(X)^2\|_\infty\le\|\mathbb EX^2\|_\infty\le\beta^2$, the variance proxy fed into matrix Bernstein (Fact 3.1).
--
--   **Formalization Note** The norm is the $L^2$ operator norm. The proof combines the platform theorems `eigenvalue_loewner_monotone` (Weyl monotonicity) and `psd_opnorm_eq_top_eigenvalue`; the empty matrix is handled separately.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): "Moreover, note that for each $i$, $\|\mathbb E\sum_m(\mathrm{clip}_{\mu_i}(X_{i,m})-\mathbb E\,\mathrm{clip}_{\mu_i}(X_{i,m}))^2\|_\infty\le M\|\mathbb E\,\mathrm{clip}_{\mu_i}(X_{i,m})^2\|_\infty\le M\beta^2$", where the second inequality uses $0\preceq\mathbb E\,\mathrm{clip}(X)^2\preceq\mathbb EX^2$ and $\|\mathbb EX^2\|_\infty\le\beta^2$, i.e. monotonicity of the operator norm on positive semidefinite matrices in the Loewner order.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem psd_loewner_opnorm_mono :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ), A.PosSemidef → (B - A).PosSemidef → B.PosSemidef ∧ ‖A‖ ≤ ‖B‖ := by sorry

end QuantumOnePCA369.PauliPCA
