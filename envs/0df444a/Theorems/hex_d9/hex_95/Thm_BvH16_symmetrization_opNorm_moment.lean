-- Prove2me | Theorems.hex_d9.hex_95.Thm_BvH16_symmetrization_opNorm_moment
-- name    : BvH16.symmetrization_opNorm_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:58:58.709782+00:00
-- url     : https://prove2.me/theorems/d995417b-cb84-5a34-9218-fb39f3aeabdf
-- title:
--   Symmetrization: $\mathbb E\|X\|^q\le\mathbb E\|X-X'\|^q$ for a centred random matrix
-- statement:
--   Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and let $X=(X_{ij})_{i,j\le n}$ be a random $n\times n$ real matrix whose entries are measurable, uniformly bounded ($|X_{ij}|\le C$ almost surely) and centred ($\mathbb E X_{ij}=0$). Let $X'$ be an independent copy of $X$, realised on the product space $(\Omega\times\Omega,\mathbb P\otimes\mathbb P)$ by $X(\omega,\omega')=X(\omega)$ and $X'(\omega,\omega')=X(\omega')$. Then for every integer $q\ge1$
--
--   $$
--   \mathbb E\,\|X\|^{q}\;\le\;\mathbb E\,\|X-X'\|^{q},
--   $$
--
--   where $\|\cdot\|$ is the spectral norm.
--
--   This is the symmetrization step of Bandeira and van Handel (proof of Corollary 3.3, used again in Remark 3.13): since $\mathbb E X'=0$, Jensen's inequality gives $\|X\|=\|X-\mathbb EX'\|\le\mathbb E'\|X-X'\|$, and convexity of $t\mapsto t^q$ upgrades this to $q$-th moments. The matrix $X-X'$ has independent symmetric entries whenever $X$ has independent entries, which reduces bounds for centred matrices to bounds for symmetric ones, at the cost of doubling the variances.
--
--   **Formalization Note** The independent copy is realised on `P.prod P` via `z.1` and `z.2`; the boundedness hypothesis guarantees all integrals involved are finite.
-- source:
--   A. S. Bandeira and R. van Handel, Sharp nonasymptotic bounds on the norm of random matrices with independent entries, Ann. Probab. 44(4) (2016) 2479-2506, https://arxiv.org/abs/1408.6185, proof of Corollary 3.3, p. 13 (E||X|| = E||X - EX'|| <= E||X - X'|| by Jensen) and Remark 3.13, p. 21

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm

open scoped Matrix
open HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory

namespace BvH16

theorem symmetrization_opNorm_moment (n q : ℕ) (hq : 1 ≤ q) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Fin n → Fin n → Ω → ℝ) (C : ℝ)
    (hmeas : ∀ i j, Measurable (W i j)) (hbd : ∀ i j, ∀ᵐ ω ∂P, |W i j ω| ≤ C)
    (hcent : ∀ i j, ∫ ω, W i j ω ∂P = 0) :
    ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ q ∂P ≤
      ∫ z, matrixOpNorm (Matrix.of fun i j => W i j z.1 - W i j z.2) ^ q ∂(P.prod P) := by sorry

end BvH16
