-- Prove2me | Theorems.hex_c1.hex_2a.Thm_ExactDynamicSSSP_ExpectedUpdate_updateWork_measurable
-- name    : ExactDynamicSSSP.ExpectedUpdate.updateWork_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:27.43749+00:00
-- url     : https://prove2.me/theorems/c12abe47-b25b-5b37-80b7-fcc7ad182b97
-- title:
--   Measurability of the actual update work $T$
-- statement:
--   Consider the random update process of Section 6: the initial weighted digraph is drawn from $\mathcal G_{n,m_0}$ with independent $U[0,C)$ weights, and the first $H$ updates use fresh weights $\nu_0,\dots,\nu_{H-1}$ and selection variables $U_0,\dots,U_{H-1}$. Write $\omega=(g,\nu,U)$ for a point of this sample space $\Omega_{n,H}$, and let $T_t(\omega)$ be the actual work (number of primitive steps, including Fibonacci-heap work) that the data structure spends on the $t$-th update, as produced by the instrumented execution `updateWork`.
--
--   **Claim.** For every $n$, source $s$, operation-type sequence and $H,t$, the map
--
--   $$\omega\longmapsto T_t(\omega)\in\mathbb N$$
--
--   is measurable on $\Omega_{n,H}$.
--
--   This guarantees that the expected work $\mathbb ET$ in Theorem 6.1 is the expectation of a genuine random variable.
--
--   **Formalization Note** $\Omega_{n,H}$ is the product of the space of arc sets (finite type) with the weight vector $\mathbb R^{n^2}$ and two copies of $\mathbb R^H$, with their product Borel structures; $\mathbb N$ carries the discrete $\sigma$-algebra.
-- source:
--   Liang–Chen–Zhang, Exact Fully Dynamic Single-Source Shortest Paths in Nonnegative Weighted Graphs, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §6 p. 7 (definition of $T$ and $\mathbb ET$); measurability clause of the formal Theorem 6.1

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- The actual work `T` of the `t`-th update is a measurable function of the initial weighted
graph, the fresh weights and the selection variables. -/
theorem updateWork_measurable (n : ℕ) (s : Fin n) (ops : ℕ → UpdKind) (H t : ℕ) :
    Measurable (fun ω : Omega n H => updateWork s ops H ω t) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
