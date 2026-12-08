-- Prove2me | Theorems.hex_bd.hex_2c.Thm_WSSRobust_corollary_43
-- name    : WSSRobust.corollary_43
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:16.199101+00:00
-- url     : https://prove2.me/theorems/bd2cfa85-c573-54e0-b962-823bb7cbd0c2
-- title:
--   Corollary 43 (confidence amplification by repetition): $\Pr[\tfrac12\|\hat p^\star-p\|_1>9E^\star]\le\gamma$ for odd $k=O(\log(1/\gamma))$
-- statement:
--   There is an absolute constant $C>0$ with the following property. Fix $\gamma\in(0,1)$, an odd $k\ge C\log(1/\gamma)$, $n\ge1$, a state $\rho$ ($p=\operatorname{spec}\rho$), $\varepsilon\ge0$ and admissible inputs $\omega_1,\dots,\omega_k\in\{E(\rho^{\otimes n}):E\in\mathcal C^\otimes_\varepsilon\}$, one fresh batch of $n$ copies each. Let the outcomes $\lambda^{(l)}\sim P(\cdot;\omega_l)$ be independent, and put $E^\star=\varepsilon+\eta(n,d)$ and $r=3E^\star$. Then the probability that some index $l$ satisfying the selection rule of Lemma 42 has $\tfrac12\|\lambda^{(l)}/n-p\|_1>9E^\star$ is at most $\gamma$. The rule: at least $\lceil k/2\rceil$ of the $\lambda^{(m)}/n$ lie within $2r$ of $\lambda^{(l)}/n$. Choosing the least such odd $k$, which is at most $C\log(1/\gamma)+2$, uses $nk=O(n\log(1/\gamma))$ copies.
--
--   Differences from the source:
--   - reading: k = O(log(1/γ)) odd → one existential absolute constant, quantified before n, d and every other variable; reason: the paper's O(·) is uniform in n and d; an absolute constant is its strongest reading
--   - reading: Pr[½‖p̂⋆ − p‖₁ > 9E⋆] ≤ γ for p̂⋆ 'any' estimate selected by the rule → the probability that some index satisfying the rule has error > 9E⋆ is ≤ γ; reason: covers every selection simultaneously, as the proof does; it implies the bound for any fixed selection policy
--   - encoding: total copies nk = O(n log(1/γ)) → stated in the description, not as a Lean conjunct; reason: it follows from the choice of the least odd k ≥ C log(1/γ) and is definitional
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Corollary 43, p. 24

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- Corollary 43 (Confidence amplification by repetition), arXiv:2610.03582v3, p. 24. There is an
absolute constant `C > 0` such that for every `γ ∈ (0, 1)` and every odd `k ≥ C log(1/γ)`: run
weak Schur sampling `k` times independently, run `l` on its own batch of `n` copies with arbitrary
admissible noise (`ω_l = E_l(ρ^{⊗n})`, `E_l ∈ C⊗_ε`), and select `p̂⋆ = λ^{(l)}/n` by the rule of
Lemma 42 with `r = 3E⋆`, `E⋆ = ε + η(n, d)`; then `Pr[½‖p̂⋆ − p‖₁ > 9E⋆] ≤ γ`, i.e. the
probability that some index satisfying the selection rule has error above `9E⋆` is at most `γ`.
The least such odd `k` is at most `C log(1/γ) + 2`, so `nk = O(n log(1/γ))` copies. -/
theorem corollary_43 :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ k : ℕ, Odd k → C * Real.log (1 / γ) ≤ k →
      ∀ (d n : ℕ), 1 ≤ n → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ ε : ℝ, 0 ≤ ε → ∀ ωs : Fin k → Op d n, (∀ l, ωs l ∈ productClass n ρ ε) →
        batchProb ωs (fun Λ => ∃ l : Fin k,
          (k + 1) / 2 ≤ (Finset.univ.filter fun m =>
              tvDist (estimate (Λ m)) (estimate (Λ l)) ≤ 2 * (3 * (ε + eta n d))).card ∧
            9 * (ε + eta n d) < loss (spec ρ) (Λ l)) ≤ γ := by sorry

end WSSRobust
