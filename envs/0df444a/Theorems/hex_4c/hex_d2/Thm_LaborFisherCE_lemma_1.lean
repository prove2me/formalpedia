-- Prove2me | Theorems.hex_4c.hex_d2.Thm_LaborFisherCE_lemma_1
-- name    : LaborFisherCE.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:06.047614+00:00
-- url     : https://prove2.me/theorems/4cd27850-4c1c-56b1-a88d-27a90166ea7e
-- title:
--   Lemma 1 — KKT points of (Dual EG) correspond one-to-one to competitive equilibria (corrected: c for d, min over L(i))
-- statement:
--   Let the linear labor market satisfy the standing assumptions and Assumption 1. For all $p,\beta,\alpha,\gamma,\lambda$: $(p,\beta,\alpha)$ is a KKT point of (Dual EG) with multipliers $(\gamma,\lambda)$ (conditions 1–5 of p. 29) **if and only if** $(p,\gamma,\lambda)$ is a competitive equilibrium, $\beta_i=\min_{\ell\in L(i)}p_\ell/v_{i\ell}$ for every user and $\alpha_j=\max_\ell p_\ell/c_{j\ell}$ for every worker.
--
--   So the map $(p,\beta,\alpha;\gamma,\lambda)\mapsto(p,\gamma,\lambda)$ is a bijection from the KKT points (with their multipliers) onto the competitive equilibria; its inverse is the construction $(p^*,\beta^*,\alpha^*;x^*,y^*)$ of p. 30.
--
--   Differences from the source:
--   - reading: one-to-one correspondence between KKT points of (Dual EG) and CE → KKT(p,β,α;γ,λ) ↔ CE(p,γ,λ) ∧ β = min ratio ∧ α = max ratio; reason: the proof's two maps (p. 30: KKT ↦ (p̄,γ̄,λ̄); CE ↦ (p*,β*,α*) with multipliers (x*,y*)); the iff makes them mutually inverse, i.e. a bijection
--   - correction: d_jℓ in (Dual EG) (p. 11) and in conditions 5 and α*_j = max_ℓ p*_ℓ/d_iℓ (pp. 29–30) → c_jℓ; reason: typo: the unit disutility is c_jℓ (Definition 1); no d_jℓ is defined. Excluded cases: none
--   - correction: β*_i = min_{ℓ∈[k]} p*_ℓ/v_iℓ (p. 30) → minimum over ℓ ∈ L(i) = {ℓ : v_iℓ > 0}; reason: the printed minimum divides by v_iℓ = 0 for ℓ ∉ L(i); a ratio p/0 = +∞ never attains the minimum, and LP (6) uses L(i) (p. 16). Excluded cases: none
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Lemma 1, p. 11

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_89.hex_d7.Def_LaborFisherCE_DualEG

/-!
# Lemma 1 — the KKT points of (Dual EG) are the competitive equilibria

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Lemma 1, p. 11 (proof: Appendix C.2,
pp. 29–30).

"There is a one-to-one correspondence between the KKT points of (Dual EG) and competitive
equilibria of the linear labor market."

**Formalization Note.**
* A KKT point is `(p, β, α)` with multipliers `(γ, λ)` satisfying conditions 1–5 of p. 29
  (`LinearMarket.DualEGKKT`; the printed `d_jℓ` is `c_jℓ`). The proof's correspondence sends the
  KKT point to the equilibrium `(p, γ, λ)` and the equilibrium `(p*, x*, y*)` to the KKT point
  `(p*, β*, α*)` with multipliers `(x*, y*)`, `β*_i = min_ℓ p*_ℓ / v_iℓ`,
  `α*_j = max_ℓ p*_ℓ / c_jℓ`.
* The statement is the exact characterization: `(p, β, α; γ, λ)` is a KKT point iff `(p, γ, λ)`
  is a competitive equilibrium and `β`, `α` are those minimum and maximum ratios. So the
  projection `(p, β, α; γ, λ) ↦ (p, γ, λ)` is a bijection from the KKT points (with their
  multipliers) onto the competitive equilibria — the "one-to-one correspondence".
* `β*_i` is the minimum over `ℓ ∈ L(i)` (`v_iℓ > 0`): the printed `min_{ℓ∈[k]}` divides by
  `v_iℓ = 0` otherwise (a ratio `p/0` would be `+∞` and never the minimum).
* Hypotheses: the standing assumptions and Assumption 1 (assumed throughout, p. 9).
-/

namespace LaborFisherCE

/-- **Lemma 1** (arXiv:2606.15060v1, p. 11): `(p, β, α)` with multipliers `(γ, λ)` is a KKT
point of (Dual EG) iff `(p, γ, λ)` is a competitive equilibrium, `β_i = min_{ℓ ∈ L(i)} p_ℓ/v_iℓ`
and `α_j = max_ℓ p_ℓ/c_jℓ`. -/
theorem lemma_1 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (p : Fin k → ℝ) (β : Fin n → ℝ) (α : Fin m → ℝ) (γ : Fin n → Fin k → ℝ)
    (lam : Fin m → Fin k → ℝ) :
    M.DualEGKKT p β α γ lam ↔ M.IsCE p γ lam ∧ M.IsMinRatio p β ∧ M.IsMaxRatio p α := by sorry

end LaborFisherCE
