-- Prove2me | Theorems.hex_63.hex_0a.Thm_LocalLindbladLearn_theorem_4_1
-- name    : LocalLindbladLearn.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:20.018513+00:00
-- url     : https://prove2.me/theorems/630ac088-1673-5763-a5f7-efd419fa28fa
-- title:
--   Experiment count lower bound $N=\Omega(\Lambda^2/\varepsilon^2)$
-- statement:
--   There is an absolute constant $c_0>0$ such that the following holds for all $k\ge1$, $n\ge1$, $\Lambda>0$ and $\varepsilon\in(0,\Lambda/16]$. Let a learner with access to the channel semigroup $\{e^{t\mathcal L}\}_{t\ge0}$ — adaptive, with arbitrary ancillas, entangling operations, measurements and adaptively chosen evolution times — perform $N$ experiments, and suppose it estimates the coefficients of every $k$-local Lindbladian on $n$ qubits with local dynamical strength at most $\Lambda$ to $\ell_\infty$ error $\varepsilon$ with probability at least $2/3$. Then
--   $$N\ge c_0\,\frac{\Lambda^2}{\varepsilon^2}.$$
--
--   Together with Theorem 3.11, this shows that the experiment count of the learner is optimal up to logarithmic factors for fixed $k$ and bounded degree.
--
--   Differences from the source:
--   - generalization: "for a fixed $k=O(1)$" → one absolute constant $c_0$ for all $k\ge1$ and $n\ge1$; reason: the hard instances are 1-local single-qubit dephasing, so the proof's constant does not depend on $k$ or $n$; each fixed $k$ is a special case
--   - reading: a learning algorithm with access to $\{e^{t\mathcal L}\}$, adaptive, ancilla-assisted → an admissible published `Protocol` (bounded number of queries) with an estimator of the coefficients; success probability `learnSuccess`, the Born probability that every coefficient of $\mathcal P_{n,k}$ and $\Gamma_k$ is within $\varepsilon$; reason: the access model of Section 1.1 (p. 2) and Section 4
--   - encoding: the learner's classical estimate → an estimator measurable on every finite history cylinder; reason: standard convention; makes the success probability a Born integral
--   - reading: $N=\Omega(\Lambda^2/\varepsilon^2)$ → $\exists$ absolute $c_0>0$: `c₀ * Λ^2 / ε^2 ≤ p.queries`; reason: standard reading of $\Omega$; the proof gives $c_0=1/1152$
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Theorem 4.1, p. 36 (PDF 38)

import Mathlib
import Definitions.hex_a1.hex_a5.Def_LocalLindbladLearn_Learners
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Theorem 4.1 (Experiment count lower bound, p. 36, PDF 38), arXiv:2606.20535v3: there is an
absolute `c₀ > 0` such that, for all `k, n ≥ 1`, `Λ > 0` and `ε ∈ (0, Λ/16]`, every adaptive,
ancilla-assisted learner that estimates the coefficients of every `k`-local Lindbladian on `n`
qubits with local dynamical strength at most `Λ` to `ℓ∞` error `ε` with probability at least `2/3`
performs at least `c₀ Λ²/ε²` experiments. -/
theorem theorem_4_1 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ Λ ε : ℝ, 0 < Λ → 0 < ε → ε ≤ Λ / 16 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Protocol n Ω) (est : List Ω → Coeffs n),
        Admissible p → EstMeasurable est →
        (∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
          (2 / 3 : ℝ≥0∞) ≤ learnSuccess p est k ε c) →
        c₀ * Λ ^ 2 / ε ^ 2 ≤ (p.queries : ℝ) := by sorry

end LocalLindbladLearn
