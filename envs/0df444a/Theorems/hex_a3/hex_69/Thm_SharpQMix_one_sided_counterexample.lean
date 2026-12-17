-- Prove2me | Theorems.hex_a3.hex_69.Thm_SharpQMix_one_sided_counterexample
-- name    : SharpQMix.one_sided_counterexample
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:35.129533+00:00
-- url     : https://prove2.me/theorems/a369ec2a-1310-536d-8681-0b11720f02a7
-- title:
--   One-sided estimate fails — $\|[A_{1/2},\log B_{1/2}]\|_1=\frac{\sqrt3}{4}\log3>\frac12\log2$
-- statement:
--   For $\varepsilon=\tfrac12$ the family (17) gives
--
--   $$
--   \|[A_{1/2},\log B_{1/2}]\|_1=\frac{\sqrt3}{4}\log 3>\frac12\log 2 .
--   $$
--
--   Since $\operatorname{Tr}A_{1/2}=\tfrac12$, the one-sided estimate $\|[A,\log B]\|_1\le p\log(1/p)$ (with $c=1$) is false for general admissible pairs: there are positive semidefinite $A\le B$ with $\operatorname{Tr}B=1$, $p=\operatorname{Tr}A$ and $\|[A,\log B]\|_1>p\log(1/p)$.
--
--   This is why the reduction of [6] from the one-sided estimate to the entangling constant $2\log d$ does not go through with $c=1$.
--
--   Differences from the source:
--   - encoding: 'false for general admissible pairs' → existence of a $2\times2$ admissible pair violating $\|[A,\log B]\|_1\le p\log(1/p)$, with $p=\operatorname{Re}\operatorname{Tr}A$; reason: a counterexample is an existence statement; the source's counterexample is $2\times2$
--   - encoding: trace norm $\|\cdot\|_1$ of a matrix → the published `WildeQIT.traceNorm` $\operatorname{Re}\operatorname{Tr}\sqrt{X^*X}$; reason: it is the sum of the singular values; same value on every matrix
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, One-sided estimate counterexample (p. 3), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix
open scoped ComplexOrder

namespace SharpQMix

/-- **One-sided estimate counterexample** (arXiv:2609.39814v1, p. 3). For `ε = 1/2` the family (17)
gives `‖[A_{1/2}, log B_{1/2}]‖₁ = (√3/4) log 3 > (1/2) log 2`; hence the one-sided estimate
`‖[A, log B]‖₁ ≤ p log(1/p)` (`c = 1`) fails for some admissible pair `0 ≤ A ≤ B`, `Tr B = 1`,
`p = Tr A`. -/
theorem one_sided_counterexample :
    WildeQIT.traceNorm (comm (Aeps (1 / 2)) (matLog (Beps (1 / 2)))) =
        Real.sqrt 3 / 4 * Real.log 3 ∧
      1 / 2 * Real.log 2 < Real.sqrt 3 / 4 * Real.log 3 ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ (B - A).PosSemidef ∧ B.trace = 1 ∧
        A.trace.re * Real.log (1 / A.trace.re) < WildeQIT.traceNorm (comm A (matLog B)) := by sorry

end SharpQMix
