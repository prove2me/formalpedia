-- Prove2me | Theorems.hex_80.hex_a2.Thm_BilateralProfitPaper_main_results
-- name    : BilateralProfitPaper.main_results
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:29:00.950723+00:00
-- url     : https://prove2.me/theorems/80a29509-5dac-53a3-a8dd-a38b4c312ef9
-- title:
--   Theorems 4.1, 5.1, 6.1 and 7.1 — the four main regret bounds of the paper, as one statement
-- statement:
--   **The four main theorems of the paper, as one statement.** This is the conjunction of the published statements of Theorems 4.1, 5.1, 6.1 and 7.1 of Brüstle, di Gregorio, Fusco and Leonardi, *Regret Bounds for Profit Maximization in Bilateral Trade: Learning the Best Posted-Price Mechanism*. Each conjunct keeps its own quantifiers and its own algorithm; in particular the statement does **not** assert that a single algorithm achieves the three upper bounds.
--
--   A broker posts prices $(p_t,q_t)\in[0,1]^2$ to a seller and a buyer with valuations $(s_t,b_t)\in[0,1]^2$, earns $\mathrm{Profit}_t(p_t,q_t)=(q_t-p_t)\mathbb 1\{s_t\le p_t\}\mathbb 1\{q_t\le b_t\}$, and observes only whether the trade happened.
--
--   1. **Theorem 4.1 (oblivious adversary).** For Algorithm 1 at resolution $K(T)$ there are constants $C>0$ and $c$ such that, for every $T\ge2$, every valuation sequence in $([0,1]^2)^T$ and every comparator $(p,q)\in[0,1]^2$,
--   $$\sum_{t=1}^T\Big(\mathrm{Profit}_t(p,q)-\mathbb E\big[\mathrm{Profit}_t(p_t,q_t)\big]\Big)\le C\,T^{2/3}(\log T)^{7/3},$$
--   and every run performs at most $C\,T^{c}$ unit-cost operations.
--
--   2. **Theorem 5.1 (MHR distributions).** There are $C>0$ and a learning algorithm with one-bit feedback (a horizon-indexed family of randomized policies on one seed space) such that, for every $T\ge2$, every pair of independent MHR seller and buyer distributions on $[0,1]$ with strictly positive densities and every comparator in $[0,1]^2$, the regret of the i.i.d. run is at most $C\sqrt T(\log T)^{5/2}$.
--
--   3. **Theorem 6.1 (regular distributions).** There are $C>0$ and a learning algorithm with one-bit feedback such that, for every $T\ge2$, every pair of independent regular distributions on $[0,1]$ with strictly positive densities and every comparator in $[0,1]^2$, the regret is at most $C\,T^{3/5}\log^5T$.
--
--   4. **Theorem 7.1 (lower bound).** There are $c>0$ and $T_0$ such that, for every $T\ge T_0$ and every randomized posted-price policy with two-bit feedback, there are independent regular distributions on $[0,1]$ with strictly positive densities and a comparator in $[0,1]^2$ against which the regret is at least $c\,T^{3/5}$.
--
--   **Formalization Note.** Each conjunct is, word for word, the statement of the corresponding published theorem (`BilateralProfit.theorem_4_1_regret_bound`, `BilateralProfitMHR.theorem_5_1_regret_bound`, `BilateralProfitRegular.theorem_6_1_regret_bound`, `BilateralProfitLB.theorem_7_1_lower_bound`), read in that theorem's own namespace; no published statement is altered. The statement was requested by the authors as a paper-wide target.
-- source:
--   Brüstle, di Gregorio, Fusco, Leonardi, Regret Bounds for Profit Maximization in Bilateral Trade: Learning the Best Posted-Price Mechanism, STOC 2027 submission (manuscript sha256 e91e8127…), Theorem 4.1 (p. 16), Theorem 5.1 (p. 30), Theorem 6.1 (p. 36), Theorem 7.1 (p. 49)

import Mathlib
import Definitions.hex_90.hex_42.Def_BilateralProfit_Algorithm1
import Definitions.hex_53.hex_a7.Def_BilateralProfitMHR_Model
import Definitions.hex_b2.hex_7b.Def_BilateralProfitRegular_Stochastic
import Definitions.hex_63.hex_9a.Def_BilateralProfitLB_Stochastic

namespace BilateralProfitPaper

theorem main_results :
    (open BilateralProfit in
      ∃ C c : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ≤ T →
        (∀ S : Fin T → ℝ × ℝ, (∀ t, S t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
            ∑ t, (profit (S t) (p, q) - expProfit (Kpin T) T S t) ≤
              C * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.log T ^ ((7 : ℝ) / 3)) ∧
        (∀ S : Fin T → ℝ × ℝ, (∀ t, S t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          ∀ ω : Fin T → Fin (Jpar (Kpin T)),
            (alg1Cost (Kpin T) T S ω : ℝ) ≤ C * (T : ℝ) ^ c)) ∧
    (open BilateralProfitMHR MeasureTheory BilateralProfit MechanismDesign.BilateralTrade in
      ∃ C : ℝ, 0 < C ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ π : (T : ℕ) → Policy T Ω, (∀ T, (π T).OneBit) ∧
          ∀ T : ℕ, 2 ≤ T → ∀ E : Environment, UnitSupport E → IsMHR E →
            ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
              (π T).regret P E.prior (p, q) ≤
                C * Real.sqrt T * Real.log T ^ ((5 : ℝ) / 2)) ∧
    (open BilateralProfitRegular MeasureTheory MechanismDesign.BilateralTrade in
      ∃ C : ℝ, 0 < C ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (π : (T : ℕ) → Policy T Ω),
          (∀ T, (π T).OneBit) ∧
          ∀ T : ℕ, 2 ≤ T → ∀ E : Environment, RegularUnit E →
            ∀ a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
              (π T).regret P E.prior a ≤ C * (T : ℝ) ^ ((3 : ℝ) / 5) * Real.log T ^ 5) ∧
    (open BilateralProfitLB MeasureTheory MechanismDesign.BilateralTrade in
      ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (π : Policy Ω),
          ∃ E : Environment, UnitSupport E ∧ E.Regular ∧
            ∃ a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
              c * (T : ℝ) ^ ((3 : ℝ) / 5) ≤ regret π P E.prior T a) := by sorry

end BilateralProfitPaper
