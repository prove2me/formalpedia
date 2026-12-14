-- Prove2me | Theorems.hex_c9.hex_cb.Thm_LocalLindbladLearn_corollary_4_3
-- name    : LocalLindbladLearn.corollary_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:18.562474+00:00
-- url     : https://prove2.me/theorems/c9cb531c-f91b-52f3-bb38-b3b82a559728
-- title:
--   Expected evolution time lower bound for adaptive learning
-- statement:
--   There is an absolute constant $c_0>0$ such that the following holds for all $k\ge1$, $n\ge1$, $\Lambda>0$ and $\varepsilon\in(0,\Lambda/16]$. Let a learner with access to $\{e^{t\mathcal L}\}_{t\ge0}$ choose a stopping time $N$ and evolution times $t_1,\dots,t_N$ adaptively from previous outcomes and internal randomness (with arbitrary ancillas and measurements), and let $T_{\mathrm{tot}}=\sum_{j=1}^Nt_j$. If it estimates the coefficients of every $k$-local Lindbladian $\mathcal L$ on $n$ qubits with local dynamical strength at most $\Lambda$ to $\ell_\infty$ error $\varepsilon$ with probability at least $2/3$, then
--   $$\sup_{\mathcal L}\ \mathbb E_{\mathcal L}[T_{\mathrm{tot}}]\ge c_0\,\frac{\Lambda}{\varepsilon^2},$$
--   the supremum over all such $\mathcal L$.
--
--   Differences from the source:
--   - generalization: "for a fixed $k=O(1)$" → one absolute constant $c_0$ for all $k\ge1$ and $n\ge1$; reason: the hard instances are 1-local single-qubit dephasing, so the proof's constant does not depend on $k$ or $n$; each fixed $k$ is a special case
--   - reading: a learner with an adaptive stopping time and evolution times → an admissible published `OpenProtocol` (stopping rule, no query bound) with a measurable estimator; success `openLearnSuccess` (probability of halting with an $\varepsilon$-close estimate); $\mathbb E_{\mathcal L}[T_{\mathrm{tot}}]$ the published `expectedTime` in $[0,\infty]$; reason: the access model of Section 1.1 and the proof of Corollary 4.3
--   - encoding: the learner's classical estimate → an estimator measurable on every finite history cylinder; reason: standard convention; makes the success probability a Born integral
--   - reading: $\sup_{\mathcal L}\mathbb E_{\mathcal L}[T_{\mathrm{tot}}]=\Omega(\Lambda/\varepsilon^2)$ → $\exists$ absolute $c_0>0$ with `ENNReal.ofReal (c₀ * Λ / ε^2) ≤ ⨆ ℒ, expectedTime p (gen ℒ)` over the class; reason: standard reading of $\Omega$; supremum in $[0,\infty]$
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Corollary 4.3, p. 40 (PDF 42)

import Mathlib
import Definitions.hex_a1.hex_a5.Def_LocalLindbladLearn_Learners
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE
import Definitions.hex_5f.hex_1a.Def_ArbLindbladLearn_Supplement_OpenAdmissible
import Definitions.hex_7e.hex_20.Def_ArbLindbladLearn_Supplement_expectedTime

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Corollary 4.3 (Evolution time lower bound for adaptive learning, p. 40, PDF 42),
arXiv:2606.20535v3: there is an absolute `c₀ > 0` such that, for all `k, n ≥ 1`, `Λ > 0` and
`ε ∈ (0, Λ/16]`, every learner with an adaptive stopping rule and adaptive evolution times that
estimates the coefficients of every `k`-local Lindbladian on `n` qubits with local dynamical
strength at most `Λ` to `ℓ∞` error `ε` with probability at least `2/3` has worst-case expected
total evolution time `sup_ℒ E_ℒ[T_tot] ≥ c₀ Λ/ε²`. -/
theorem corollary_4_3 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ Λ ε : ℝ, 0 < Λ → 0 < ε → ε ≤ Λ / 16 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (p : OpenProtocol n Ω) (est : List Ω → Coeffs n),
        OpenAdmissible p → EstMeasurable est →
        (∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
          (2 / 3 : ℝ≥0∞) ≤ openLearnSuccess p est k ε c) →
        ENNReal.ofReal (c₀ * Λ / ε ^ 2) ≤
          ⨆ c : {c : Coeffs n // IsLindbladCoeffs c ∧ IsKLocal k c ∧ LocalStrengthLE c Λ},
            expectedTime p (gen c.1) := by sorry

end LocalLindbladLearn
