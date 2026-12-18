-- Prove2me | Theorems.hex_7b.hex_1e.Thm_EqualPay_lemma_5_8
-- name    : EqualPay.lemma_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:36.211369+00:00
-- url     : https://prove2.me/theorems/7b1e8eca-5921-5a54-9cec-2200006b63ac
-- title:
--   Lemma 5.8 — the line-17 contract of Algorithm 3 keeps a ln ln n/(1980 ln n) fraction of the profit
-- statement:
--   For every instance with XOS $f$, every input $(\alpha^\star,S^\star)$ of Algorithm 3 (a contract with $\sum_i\alpha^\star_i<1$, $S^\star\in NE(\alpha^\star)$) and every run returning in line 17, some $S\in NE(\alpha)$ has $(1-\sum_j\alpha_j)f(S)\ge\frac{\ln\ln n}{1980\ln n}(1-\sum_j\alpha^\star_j)f(S^\star)$.
--
--   Differences from the source:
--   - generalization: n with ln ln n > 0 (n ≥ 3, as the proof via Lemma 5.7 needs) → every n; reason: for n ≤ 2 the factor is ≤ 0 (Lean's log 0 = 0), and the bound follows from Σα ≤ 3/4 and NE(α) ≠ ∅
--   - encoding: the output of Algorithm 3 → every run of the relation IsAlg3Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 5.8, p. 26

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 5.8** (arXiv:2601.15478v2, p. 26). Let `α` be the contract returned in line 17 of Algorithm 3. There
exists an equilibrium `S ∈ NE(α)` with
`(1 − Σ_j α_j) f(S) ≥ (ln ln n/(1980 ln n))(1 − Σ_j α⋆_j) f(S⋆)`.

**Formalization Note** XOS `f`; every input `(α⋆, S⋆)` (a contract with `Σ α⋆ < 1`, `S⋆ ∈ NE(α⋆)`) and every run
returning in line 17. Stated for every `n`: for `n ≤ 2` the factor `ln ln n/(1980 ln n)` is `≤ 0` (Lean's
`log 0 = 0`), so the bound then follows from `Σα ≤ 3/4` and `NE(α) ≠ ∅`. -/
theorem lemma_5_8 {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hxos : IsXOS I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large = none) :
    ∃ S, I.IsNE tr.out S ∧
      Real.log (Real.log n) / (1980 * Real.log n) * I.principalUtil αs Ss ≤ I.principalUtil tr.out S := by sorry

end EqualPay
