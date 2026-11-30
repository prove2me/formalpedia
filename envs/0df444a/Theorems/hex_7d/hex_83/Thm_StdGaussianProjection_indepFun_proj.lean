-- Prove2me | Theorems.hex_7d.hex_83.Thm_StdGaussianProjection_indepFun_proj
-- name    : StdGaussianProjection.indepFun_proj
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-29T00:42:30.22123+00:00
-- url     : https://prove2.me/theorems/7d835958-898a-5a4d-82c9-f42608f9fdea
-- title:
--   Standard Gaussian vector: $PG$ and $G-PG$ are independent for an orthogonal projection $P$
-- statement:
--   This is the independence of the two orthogonal components of a standard Gaussian vector.
--
--   Let $E$ be a finite-dimensional real inner product space and let $G\sim N(0,I_E)$ be a standard Gaussian vector in $E$. Let $P:E\to E$ be an orthogonal projection, that is, a linear map with $\langle Px,y\rangle=\langle x,Py\rangle$ for all $x,y\in E$ and $P^2=P$. Then the random vectors
--
--   $$
--   PG\qquad\text{and}\qquad G-PG
--   $$
--
--   are independent.
--
--   Equivalently, for the subspace $W=\operatorname{ran}P$, the components of $G$ in $W$ and in $W^\perp$ are independent. This is the basic step of Gaussian conditioning: after $G$ has been observed along $W$, the unobserved part $G-PG$ keeps its law. It is used for adaptive linear measurements of a Gaussian vector and in lower bounds for query algorithms with Gaussian hard instances.
--
--   **Formalization Note** The law $N(0,I_E)$ is Mathlib's `stdGaussian E`. The probability space is $E$ itself with this measure, so the two random vectors are the maps $G\mapsto PG$ and $G\mapsto G-PG$ on $E$. The map $P$ is a continuous linear map, and self-adjointness and idempotence are stated pointwise. No further assumption is made on $P$; the cases $P=0$ and $P=\mathrm{id}$ are included.
-- source:
--   Classical fact: jointly Gaussian vectors with zero cross-covariance are independent; stated here for the two components $PG$, $G-PG$ of a standard Gaussian vector along one orthogonal projection. It is the step of the proof of Lemma 3.4 (Gaussian conditioning) of H. Zhou, T. Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813, https://arxiv.org/abs/2611.05813, p. 17, in which two projections of the Gaussian vector with vanishing cross-covariance are concluded to be independent. First used in the accepted proof of `SampQueryLB.WarmSLC.lemma_7_3`.

import Mathlib

namespace StdGaussianProjection

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- **Independence of the two parts of a standard Gaussian vector along an orthogonal
projection.** Let `E` be a finite-dimensional real inner product space, let `G` have the
standard Gaussian law `N(0, I_E)` (`stdGaussian E`), and let `P` be an orthogonal projection of
`E`: a linear map that is self-adjoint (`hsa`) and idempotent (`hidem`). Then `P G` and
`G - P G` are independent.

**Formalization Note.** The probability space is `E` with the measure `stdGaussian E`, and the
two random vectors are the maps `fun G => P G` and `fun G => G - P G`. Independence is
`ProbabilityTheory.IndepFun`. The cases `P = 0` and `P = id` are included. -/
theorem indepFun_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : E →L[ℝ] E)
    (hsa : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫) (hidem : ∀ x : E, P (P x) = P x) :
    IndepFun (fun G : E => P G) (fun G : E => G - P G) (stdGaussian E) := by sorry

end StdGaussianProjection
