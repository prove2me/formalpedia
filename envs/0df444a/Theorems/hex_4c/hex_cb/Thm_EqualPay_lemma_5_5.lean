-- Prove2me | Theorems.hex_4c.hex_cb.Thm_EqualPay_lemma_5_5
-- name    : EqualPay.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:54.205726+00:00
-- url     : https://prove2.me/theorems/4ccb39ee-7a23-515b-b5b9-d4d7906fa52c
-- title:
--   Lemma 5.5 — the large-agent contract of Algorithm 3 is equal-pay and keeps 2/9 of the profit
-- statement:
--   For every instance with subadditive $f$, every contract $\alpha^\star$ with $\sum_i\alpha^\star_i<1$, every $S^\star\in NE(\alpha^\star)$ and every run of Algorithm 3 that returns in line 6: the returned $\alpha$ is equal-pay and some $S\in NE(\alpha)$ has $(1-\sum_i\alpha_i)f(S)\ge\frac29(1-\sum_i\alpha^\star_i)f(S^\star)$.
--
--   Differences from the source:
--   - encoding: the output of Algorithm 3 → every run of the relation IsAlg3Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 5.5, p. 24 (proof p. 25)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 5.5** (arXiv:2601.15478v2, p. 24; proof p. 25). Consider any subadditive `f`, any `α⋆` with
`Σ_i α⋆_i < 1` and any `S⋆ ∈ NE(α⋆)`. If Algorithm 3 returns a contract `α` in line 6, it is equal-pay, and there is
an equilibrium `S ∈ NE(α)` with `(1 − Σ_i α_i) f(S) ≥ (2/9)(1 − Σ_i α⋆_i) f(S⋆)`. -/
theorem lemma_5_5 {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hsub : IsSubadditive I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large ≠ none) :
    IsEqualPay tr.out ∧ ∃ S, I.IsNE tr.out S ∧ (2 / 9) * I.principalUtil αs Ss ≤ I.principalUtil tr.out S := by sorry

end EqualPay
