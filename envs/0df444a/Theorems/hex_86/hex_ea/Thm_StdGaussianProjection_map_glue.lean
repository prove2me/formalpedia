-- Prove2me | Theorems.hex_86.hex_ea.Thm_StdGaussianProjection_map_glue
-- name    : StdGaussianProjection.map_glue
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-29T00:42:30.169687+00:00
-- url     : https://prove2.me/theorems/86ead31f-e333-54fd-8d1b-4730f5c26c46
-- title:
--   Gluing two independent standard Gaussian vectors along an orthogonal projection: $PG'+(G-PG)\sim N(0,I_E)$
-- statement:
--   This is a resampling identity for the standard Gaussian law.
--
--   Let $E$ be a finite-dimensional real inner product space and let $P:E\to E$ be an orthogonal projection, that is, a linear map with $\langle Px,y\rangle=\langle x,Py\rangle$ for all $x,y\in E$ and $P^2=P$. Let $G'$ and $G$ be independent random vectors in $E$, each with the standard Gaussian law $N(0,I_E)$. Then
--
--   $$
--   PG'+(G-PG)\ \sim\ N(0,I_E).
--   $$
--
--   In words: replacing the component of $G$ in the range of $P$ by the corresponding component of an independent copy gives again a standard Gaussian vector. The identity realizes one Gaussian vector from two independent sources. It is used in simulation arguments in which part of the hidden Gaussian coefficients of a random instance is supplied by the random seed of an algorithm.
--
--   **Formalization Note** The pair $(G',G)$ is the identity map of $E\times E$ under the product measure `(stdGaussian E).prod (stdGaussian E)`, and the statement is the equality of the push-forward of this measure under $(g',g)\mapsto Pg'+(g-Pg)$ with `stdGaussian E`. The map $P$ is a continuous linear map, and self-adjointness and idempotence are stated pointwise.
-- source:
--   Infrastructure lemma, not stated as a separate result in a paper. It is the measure-theoretic form of the step, in the proofs of Lemma 5.10 and Lemma 5.11 (Fact 7) of H. Zhou, T. Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813, https://arxiv.org/abs/2611.05813, pp. 46-47, in which the Gaussian coefficient vector is split into independent parts and one part is moved to the seed of the algorithm. First used in the accepted proof of `SampQueryLB.WarmSLC.lemma_7_3`.

import Mathlib

namespace StdGaussianProjection

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- **Gluing two independent standard Gaussian vectors along an orthogonal projection.**
Let `E` be a finite-dimensional real inner product space and `P` an orthogonal projection of
`E`: a linear map that is self-adjoint (`hsa`) and idempotent (`hidem`). If `G'` and `G` are
independent, each with the standard Gaussian law `N(0, I_E)`, then `P G' + (G - P G)` has the
law `N(0, I_E)`.

**Formalization Note.** The pair `(G', G)` is the identity of `E × E` under the product measure
`(stdGaussian E).prod (stdGaussian E)`. The statement is the equality of the push-forward of
this measure under `(g', g) => P g' + (g - P g)` with `stdGaussian E`. -/
theorem map_glue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : E →L[ℝ] E)
    (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫) (hidem : ∀ x : E, P (P x) = P x) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => P z.1 + (z.2 - P z.2)) =
      stdGaussian E := by sorry

end StdGaussianProjection
