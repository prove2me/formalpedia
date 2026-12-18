-- Prove2me | Theorems.hex_8b.hex_02.Thm_EqualPay_proposition_B_11
-- name    : EqualPay.proposition_B_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:48.225778+00:00
-- url     : https://prove2.me/theorems/8b0200b6-b703-5105-b4b9-b54fc1b9bee9
-- title:
--   Proposition B.11 (corrected: S† ⊇ S⋆_i in line 4; Algorithm 3's bucket loop) — Algorithm 5 keeps ln ln n/(132 ln n) of any BEST objective
-- statement:
--   For every instance with GS $f$, every objective $\varphi$ BEST on it, every contract $\alpha^\star$ with $\sum_i\alpha^\star_i<1$, every $S^\star\in NE(\alpha^\star)$ and every run of the repaired Algorithm 5, the returned $(\alpha,S)$ has $\alpha$ an equal-pay Appendix B contract, $S\in NE(\alpha)$ and $\varphi(\alpha,S)\ge\frac{\ln\ln n}{132\ln n}\varphi(\alpha^\star,S^\star)$.
--
--   Differences from the source:
--   - correction: line 4: S† any best response of agent i to α⋆|_i → S† a best response containing S⋆_i; reason: false under arbitrary tie-breaking: n = 3, agent 1 with T_1 = {a, b}, f(S) = max{1[a ∈ S], ε 1[b ∈ S]} (unit demand, GS), c_a = 0.6(1 − ε), c_b = 0, α⋆_1 = 0.6, S⋆ = {a}, agents 2, 3 own one action of cost 1 and zero marginal with α⋆ = 0; line 4 may pick {b}, and then φ = profit returns ε < (ln ln 3/(132 ln 3)) · 0.4 for ε = 10^{-6}. The proof uses f(S†) ≥ f(S⋆_i) and monotonicity of φ, which need S⋆_i ⊆ S†; such a best response exists by Lemma B.3 [FGPS26]. Excluded: the other best responses
--   - correction: lines 8–13: h ← 1, a_h ← 1, while a_h < k → the bucket loop of Algorithm 3 (every small agent is in a bucket); reason: the printed loop skips agent k when a_h = k; the proof cites 'the same analysis as Lemma 5.7', i.e. Algorithm 3's buckets. Excluded: nothing
--   - generalization: n with ln ln n > 0 (n ≥ 3) → every n; reason: for n ≤ 2 the factor is ≤ 0 (Lean's log 0 = 0) while φ ≥ u_P ≥ 0 on Appendix B contracts
--   - reading: the returned pair (α, S) (Algorithm 5's output: an equal-pay contract and S ∈ NE(α)) → α an equal-pay Appendix B contract and S ∈ NE(α), as conclusions; reason: Algorithm 5's output specification (p. 37) and the convention Σα ≤ 1 (p. 33)
--   - encoding: prices c/0 = ∞ (lines 4, 18) → price 2; reason: with 0 ≤ f ≤ 1 monotone no demand bundle contains an action of price 2, so the demand sets coincide
--   - generalization: φ a BEST objective (Definitions B.1, B.2: BEST on every instance, computed by a polynomial-time value-oracle algorithm) → φ any real function of (α, S) that is BEST on the given instance; reason: the statement concerns one instance; every BEST objective restricts to one that is BEST on it
--   - encoding: the output of Algorithm 5 → every run of the relation IsAlg5Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Proposition B.11, p. 36; Algorithm 5, p. 37

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST
import Definitions.hex_ea.hex_51.Def_EqualPay_Alg5

set_option autoImplicit false

namespace EqualPay

/-- **Proposition B.11** (arXiv:2601.15478v2, p. 36), for the repaired Algorithm 5. The contract and equilibrium pair
`(α, S)` returned by Algorithm 5 satisfies `φ(α, S) ≥ (ln ln n/(132 ln n)) φ(α⋆, S⋆)`.

**Formalization Note** For every `n` (for `n ≤ 2` the factor is `≤ 0` under Lean's `log 0 = 0`), GS `f`, every BEST objective `φ` on the instance, every contract `α⋆` with
`Σα⋆ < 1` (Algorithm 5's input), `S⋆ ∈ NE(α⋆)` and every run of Algorithm 5 with the declared repairs (line 4
picks a best response containing `S⋆_i`; the buckets are Algorithm 3's): the returned `α` is an equal-pay Appendix B
contract, `S ∈ NE(α)`, and the bound holds. -/
theorem proposition_B_11 {n m : ℕ} (I : Instance n m) (hI : I.IsValid)
    (hgs : IsGrossSubstitutes I.f) (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) (hφ : I.IsBESTOn φ)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg5Trace n m) (htr : IsAlg5Run I φ αs Ss tr) :
    IsIRContract tr.outα ∧ IsEqualPay tr.outα ∧ I.IsNE tr.outα tr.outS ∧
      Real.log (Real.log n) / (132 * Real.log n) * φ αs Ss ≤ φ tr.outα tr.outS := by sorry

end EqualPay
