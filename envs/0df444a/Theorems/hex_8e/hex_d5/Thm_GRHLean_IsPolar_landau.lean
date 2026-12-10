-- Prove2me | Theorems.hex_8e.hex_d5.Thm_GRHLean_IsPolar_landau
-- name    : GRHLean.IsPolar.landau
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T07:52:24.953307+00:00
-- url     : https://prove2.me/theorems/8ed5e371-e64a-580d-966d-cfaef1d76821
-- title:
--   Landau's lemma for one-signed Dirichlet integrals (GRHLean)
-- statement:
--   **Landau's lemma.** Let $E:\mathbb R\to\mathbb R$ and $r:\mathbb C\to\mathbb C$ satisfy `GRHLean.IsPolar E r`: $E$ is measurable with $|E(v)| \le C e^{v}$ for $v \ge 0$, and the transform $\Phi(s) = \int_0^\infty E(v)\,e^{(1-s)v}\,dv$ (for $\operatorname{Re} s > 2$) continues to a meromorphic $\Phi$ such that $(s-1)\Phi(s)$ is analytic on $\operatorname{Re} s \ge 1$ and $(z-\rho)\Phi(z) \to r(\rho)$ as $z \to \rho$ for every $\rho$ with $\operatorname{Re}\rho > 0$.
--
--   Let $\beta > 0$. Suppose $\operatorname{Re} r(x) \ge 0$ for every real $x > \beta$, and $E(v) \le e^{(\beta-1)v}$ for all large $v$. Then $r(\rho) = 0$ for every $\rho$ with $\operatorname{Re}\rho > \beta$.
--
--   This is Landau's classical lemma on Dirichlet integrals of one sign: such an integral is singular at the real point of its abscissa of convergence, so $\Phi$ has no poles to the right of $\beta$.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L88, lemma IsPolar.landau

import Mathlib
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_37.hex_75.Def_GRHLeanT002

-- from GRHLean.Lib.Analytic.Landau.PolarLandau

section
-- module Lib.Analytic.Landau.PolarLandau
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- Landau's lemma. Let E satisfy `IsPolar` with residues r, and let β > 0. If re r(x) ≥ 0 for
all real x > β and E(v) ≤ e^{(β−1)v} for large v, then r(ρ) = 0 whenever re ρ > β.

Known result: Landau's lemma on Dirichlet integrals of one sign. -/
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by
  sorry

end GRHLean
end
