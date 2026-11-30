-- Prove2me | Theorems.hex_d8.hex_bf.Thm_BosonicResources_theorem_S4
-- name    : BosonicResources.theorem_S4
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:34:03.064555+00:00
-- url     : https://prove2.me/theorems/d8bf93bc-1bf0-539c-9d49-8550ac04f1f9
-- title:
--   Theorem S4: $\Omega\big(n^2/(\varepsilon^2\log(n/\varepsilon))\big)$ copies are necessary to learn pure Gaussian states
-- statement:
--   Throughout, $\rho(\mu,\Sigma)$ denotes the $n$-mode Gaussian state with mean $\mu\in\mathbb R^{2n}$ and covariance matrix $\Sigma$, a real $2n\times 2n$ matrix; quadratures are ordered $(x_1,\dots,x_n,p_1,\dots,p_n)$ and the vacuum has covariance $\tfrac12 I$. A *learner on $N$ copies* is a POVM on the $N$-copy Hilbert space, possibly entangled across the copies, whose outcome is the estimate $\hat\rho$, a density operator. It *learns $\rho$ to trace distance $\varepsilon$* if, measured on $\rho^{\otimes N}$, its outcome satisfies $D_{\mathrm{tr}}(\hat\rho,\rho)=\tfrac12\|\hat\rho-\rho\|_1\le\varepsilon$ with probability at least $2/3$. A state is *pure* if it is a rank-one projector, and $\log$ is the natural logarithm.
--
--   There are universal constants $c>0$, $\varepsilon_0>0$, $E_0\in\mathbb R$ and $n_0\in\mathbb N$ such that for every $n\ge n_0$, every $\varepsilon\in(0,\varepsilon_0)$, every $N$ and every learner $P$ on $N$ copies: if $P$ learns to trace distance $\varepsilon$ every *pure* zero-mean $n$-mode Gaussian state $\rho(0,\Sigma)$ with $\|\Sigma\|_{\mathrm{op}}\le E_0$, then
--
--   $$
--   N\ \ge\ c\,\frac{n^{2}}{\varepsilon^{2}\log(n/\varepsilon)} .
--   $$
--
--   This is the lower bound of the paper for pure states: no measurement, Gaussian or not, entangled across the copies or not, learns pure $n$-mode Gaussian states with fewer than order $n^2/\varepsilon^2$ copies up to a logarithmic factor, which matches the upper bound of Theorem 5 achieved with Gaussian measurements. It is the second claim of Theorem 3 of the main text.
--
--   **Formalization Note** The statement is, word for word, the second claim of `BosonicResources.theorem_3`, with its own constants. $\Omega(\cdot)$ is a universal constant with thresholds $n_0$, $\varepsilon_0$ (Theorem S4 has $\varepsilon\le0.03$, and the ensemble of its proof needs $n>9$). The bound is written with $\log(n/\varepsilon)$ as in Theorem 3 of the main text; Theorem S4 writes $\log(n/\varepsilon^{2})$, and $\log(n/\varepsilon^{2})\le2\log(n/\varepsilon)$ for $n\ge1$, so the two forms differ by a factor $2$ in $c$. For $n\ge1$ and $\varepsilon<1$ the argument $n/\varepsilon$ exceeds $1$. $\|\Sigma\|_{\mathrm{op}}\le E_0$ is encoded as positive semidefiniteness of $E_0\cdot I-\Sigma$. The learner is a POVM whose outcome is the estimate (`BosonicLearn.collectiveSuccess`); purity is `IsPure`.
-- source:
--   Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, What resources are needed for optimal learning of bosonic Gaussian states?, https://arxiv.org/abs/2603.18136, App. C.2, Theorem S4; Sec. 3.2, Theorem 3 (second claim)

import Mathlib
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- **Theorem S4 (Lower bound for pure Gaussian states with arbitrary measurements).**
Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, *What resources are needed for optimal learning of bosonic
Gaussian states?*, arXiv:2603.18136, Theorem S4 (App. C.2): "For any algorithm that learns an unknown zero-mean n-mode
Gaussian state ρ(0,Σ) to trace distance precision ε ≤ 0.03 with probability at least 2/3 using any POVM measurements,
the number of copies must satisfy N = Ω(n²/(ε² log(n/ε²))). This holds even with the promise that ‖Σ‖_op = O(1) and/or
the unknown state is a zero-mean pure state." Main text, Theorem 3: "even if ρ is promised to be pure,
N = Ω̃(n²/ε²) = Ω(n²/(ε² log(n/ε))) copies are still necessary."

There are constants `c > 0`, `ε₀ > 0`, `E₀` and `n₀` such that for every `n ≥ n₀`, `ε ∈ (0, ε₀)`, every `N` and every
POVM on `N` copies (entangled across copies) whose outcome is the estimate: if every pure zero-mean Gaussian state
with `‖Σ‖_op ≤ E₀` is learned to trace distance `ε` with probability at least `2/3`, then `N ≥ c n²/(ε² log(n/ε))`.

**Formalization Note.** This is, word for word, the second claim of the published `BosonicResources.theorem_3`, with
its own constants. `Ω(·)` is a universal constant with thresholds `n₀`, `ε₀` (Theorem S4 has `ε ≤ 0.03`; the ensemble
of the proof needs `n > 9`). The bound is written with `log(n/ε)` as in Theorem 3; `log(n/ε²) ≤ 2 log(n/ε)` for
`n ≥ 1`, so the two forms differ by a factor `2` in `c`. `log` is the natural logarithm. `‖Σ‖_op ≤ E₀` is
`E₀·I − Σ ⪰ 0`. -/
theorem theorem_S4 :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            IsPure ρ → IsGaussianState ρ 0 S →
            (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
            ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
          c * ((n : ℝ) ^ 2 / (ε ^ 2 * Real.log ((n : ℝ) / ε))) ≤ N := by sorry

end BosonicResources
