-- Prove2me | Theorems.hex_96.hex_0d.Thm_LocalLindbladLearn_theorem_4_2
-- name    : LocalLindbladLearn.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:22.046964+00:00
-- url     : https://prove2.me/theorems/960d8786-5c6f-5616-85c1-94b6f76c9a43
-- title:
--   Evolution-time lower bound $T_{\mathrm{tot}}=\Omega(\Lambda/\varepsilon^2)$
-- statement:
--   There is an absolute constant $c_0>0$ such that the following holds for all $k\ge1$, $n\ge1$, $\Lambda>0$ and $\varepsilon\in(0,\Lambda/16]$. Let a learner with access to $\{e^{t\mathcal L}\}_{t\ge0}$ — adaptive and ancilla-assisted — have total evolution time $T_{\mathrm{tot}}=\sum_jt_j\le T$ on every run, and suppose it estimates the coefficients of every $k$-local Lindbladian on $n$ qubits with local dynamical strength at most $\Lambda$ to $\ell_\infty$ error $\varepsilon$ with probability at least $2/3$. Then
--   $$T\ge c_0\,\frac{\Lambda}{\varepsilon^2}.$$
--
--   Differences from the source:
--   - generalization: "for a fixed $k=O(1)$" → one absolute constant $c_0$ for all $k\ge1$ and $n\ge1$; reason: the hard instances are 1-local single-qubit dephasing, so the proof's constant does not depend on $k$ or $n$; each fixed $k$ is a special case
--   - reading: a learning algorithm with access to $\{e^{t\mathcal L}\}$, adaptive, ancilla-assisted → an admissible published `Protocol` (bounded number of queries) with an estimator of the coefficients; success probability `learnSuccess`, the Born probability that every coefficient of $\mathcal P_{n,k}$ and $\Gamma_k$ is within $\varepsilon$; reason: the access model of Section 1.1 (p. 2) and Section 4
--   - encoding: the learner's classical estimate → an estimator measurable on every finite history cylinder; reason: standard convention; makes the success probability a Born integral
--   - reading: the total evolution time $T_{\mathrm{tot}}$ of the algorithm → a bound $T$ on $\sum_jt_j$ over every complete branch (published `TimeAtMost p T`); reason: the evolution times may be adaptive; the worst case over runs is the algorithm's total evolution time (the expected-time version is Corollary 4.3)
--   - reading: $T_{\mathrm{tot}}=\Omega(\Lambda/\varepsilon^2)$ → $\exists$ absolute $c_0>0$: `c₀ * Λ / ε^2 ≤ T`; reason: standard reading of $\Omega$; the proof gives $c_0=1/288$
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Theorem 4.2, p. 38 (PDF 40)

import Mathlib
import Definitions.hex_a1.hex_a5.Def_LocalLindbladLearn_Learners
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Theorem 4.2 (Evolution-time lower bound, p. 38, PDF 40), arXiv:2606.20535v3: there is an
absolute `c₀ > 0` such that, for all `k, n ≥ 1`, `Λ > 0` and `ε ∈ (0, Λ/16]`, every adaptive,
ancilla-assisted learner whose total evolution time is at most `T` on every run, and that
estimates the coefficients of every `k`-local Lindbladian on `n` qubits with local dynamical
strength at most `Λ` to `ℓ∞` error `ε` with probability at least `2/3`, has `T ≥ c₀ Λ/ε²`. -/
theorem theorem_4_2 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ Λ ε : ℝ, 0 < Λ → 0 < ε → ε ≤ Λ / 16 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Protocol n Ω) (est : List Ω → Coeffs n) (T : ℝ),
        Admissible p → EstMeasurable est → TimeAtMost p T →
        (∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
          (2 / 3 : ℝ≥0∞) ≤ learnSuccess p est k ε c) →
        c₀ * Λ / ε ^ 2 ≤ T := by sorry

end LocalLindbladLearn
