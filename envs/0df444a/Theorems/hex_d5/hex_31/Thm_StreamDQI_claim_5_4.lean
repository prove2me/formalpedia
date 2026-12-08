-- Prove2me | Theorems.hex_d5.hex_31.Thm_StreamDQI_claim_5_4
-- name    : StreamDQI.claim_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:13.270082+00:00
-- url     : https://prove2.me/theorems/d53121db-b921-5d5a-a139-229b0441dcf5
-- title:
--   Claim 5.4 (proof of Theorem 1.6) (p. 23): near-optimal DQI: the accept-and-bad probability is O_α(1/n)
-- statement:
--   Setting of Section 5.1: $\alpha\in(0,1)$, $\varepsilon=1-\alpha$, $\lambda\in(0,1/2)$ with $\beta>1-\varepsilon/8$, $\tau\in(\lambda,1/2)$, $d=\lfloor\tau n\rfloor$, and an integer $r$ as in Lemma 5.3 ($r\le\varepsilon n/4$, $\Pr_R[e\notin G_R]\le1/n$ for $e\in B_d$). Sampling a uniform $r$-subset $R$, measuring $\{\Pi_R,I-\Pi_R\}$ on $|\Psi\rangle$ and, on acceptance, measuring $V_R|\Phi_R\rangle/\|\Phi_R\|$ to get $(u,v)$: there is $C$ (depending on $\alpha,\lambda,\tau$) such that for every $\ell\ge1$, prime $q\ge3$, such $r$ and instance, $\Pr[\text{accept and }\mathrm{score}(u)<\alpha n]=\mathbb E_R\sum_{\mathrm{score}(u)<\alpha n}|\langle(u,v)|V_R\Pi_R|\Psi\rangle|^2\le C/n$.
--
--   Differences from the source:
--   - generalization: r chosen as in Lemma 5.3 (for q ≥ Ω_τ(ℓ log(ℓ+1))) → every integer r with the two properties of Lemma 5.3, for every prime q ≥ 3; reason: the proof uses only r ≤ εn/4 and Pr_R[e ∉ G_R] ≤ 1/n (through (5.6)); Lemma 5.3 supplies such r
--   - generalization: λ, τ fixed constants depending on α; constant O_α → every admissible λ and τ, constant depending on α, λ, τ; reason: holds for each admissible choice and so for the paper's
-- source:
--   arXiv:2610.01902v2, Claim 5.4, p. 23

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-- **Claim 5.4** (arXiv:2610.01902v2, p. 23). Setting of Section 5.1: `α ∈ (0, 1)`,
`ε = 1 − α`, `λ ∈ (0, 1/2)` with `β = 1/2 + √(λ(1 − λ)) > 1 − ε/8`, `τ ∈ (λ, 1/2)`,
`d = ⌊τ n⌋`, `|Ψ⟩` of (5.1), and an integer `r` as in Lemma 5.3 (`r ≤ ε n/4` and
`Pr_R[e ∉ G_R] ≤ 1/n` for every `e ∈ B_d`). The algorithm samples a uniform `r`-subset `R`,
measures `{Π_R, I − Π_R}` on `|Ψ⟩`, and on acceptance measures `V_R |Φ_R⟩/‖Φ_R‖` (5.7) to get
`(u, v)`. The probability that the projection succeeds but `score(u) < α n` is `O_α(1/n)`:
`E_R ∑_{(u, v) : score(u) < α n} |⟨(u, v)|V_R Π_R|Ψ⟩|² ≤ C/n`. -/
theorem claim_5_4 (α lam τ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hlam' : lam < 1 / 2) (hβ : 1 - (1 - α) / 8 < betaOf lam) (hτ : lam < τ)
    (hτ' : τ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → 3 ≤ q →
      ∀ r : ℕ, (r : ℝ) ≤ (1 - α) * ((q : ℝ) - 1) / 4 →
        (∀ e ∈ ball (ℓ := ℓ) (dTau τ q : ℤ),
          avgSubset (q - 1) r (fun R => if e ∈ isoSet τ R then 0 else 1) ≤ 1 / ((q : ℝ) - 1)) →
        ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
          avgSubset (q - 1) r (fun R =>
            ∑ y ∈ Finset.univ.filter (fun y : (Fin (Kdim q ℓ) → ZMod q) × ({i // i ∈ R} → Sym q ℓ) =>
                (score S y.1 : ℝ) < α * ((q : ℝ) - 1)),
              ‖VRmap R (projR τ R (PsiState lam S)) y‖ ^ 2) ≤ C / ((q : ℝ) - 1) := by sorry

end StreamDQI
