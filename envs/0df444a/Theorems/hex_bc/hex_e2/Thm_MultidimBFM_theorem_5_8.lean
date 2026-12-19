-- Prove2me | Theorems.hex_bc.hex_e2.Thm_MultidimBFM_theorem_5_8
-- name    : MultidimBFM.theorem_5_8
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:42:11.670879+00:00
-- url     : https://prove2.me/theorems/bce2b76e-559c-5623-8ed9-be53e21be2b7
-- title:
--   Theorem 5.8 — Algorithm Additive (λ = 0.125, suitable p) is a polytime universally BF mechanism with O(1) approximation (corrected: ∅ at V₁ = 0)
-- statement:
--   For all $\beta,\gamma\ge1$ there are $p\in[0,1]$ and $\alpha>0$ (depending only on $\beta,\gamma$) such that for every instance with an additive valuation $v\ge0$, classes of additive cost functions (no no-overbidding) and $B>0$, every $\beta$-approximation rule for $V^*_1$ reading only $N_1$'s reports, every $\gamma$-approximation rule for the $\mathrm{opt}_i$ and all selection rules, Algorithm Additive with $\lambda=0.125$ and this $p$, together with suitable payments, is universally budget feasible with expected value at least $\alpha\cdot\mathrm{OPT}_{Bench}(v,B,c)$ on every $c\in C$.
--
--   **Polytime clause.** For every $\beta,\gamma>1$ there are $p\in[0,1]$, $\alpha>0$, one program $P$ (no oracle) and one polynomial $p'$ such that for every additive instance given explicitly (rational item values $a_e\ge0$, rational $B>0$, rational item costs $b_e$) with additive cost classes, there are a $\beta$-approximation of $V^*_1$ reading only $N_1$'s reports, a step-3 knapsack rule, a $\gamma$-approximation rule for the $\mathrm{opt}_i$, a minimum-cost rule and payments such that the mixture is universally budget feasible with expected value $\ge\alpha\cdot\mathrm{OPT}_{Bench}$ and $P$ runs it: every run halts within $p'(|\text{input}|)$ work and the output list has the mixture's law.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive costs → C_i ⊆ additive cost functions of player i; reason: the theorem holds for every such class
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - encoding: opt′_i, a γ-approximation to opt_i → any rule apx i (c_i) with opt_i/γ ≤ opt′_i ≤ opt_i, reading only player i’s report, for any γ ≥ 1; reason: the subroutine is any γ-approximation algorithm run on player i’s report
--   - encoding: O(1) approximation; β-approximation algorithm for the knapsack problem in step 2 → ∃ α > 0 chosen after β, γ and before the instance; any rule knap with V*₁/β ≤ V₁ ≤ V*₁ that reads only N₁’s reports; reason: β and γ are the algorithm’s fixed parameters; the paper’s constant is p/(512β)
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
--   - correction: Val = max_{i ∈ N₁} opt′_i used as a divisor for every value → no output (and no payment) when Val ≤ 0; reason: the weights ⌈2n v_e/Val⌉ and M⁽¹⁾’s price Val/(2B) divide by Val; Val = 0 happens when N₁ = ∅; the value bound is proved on the event where the second-best player is in N₁, where Val ≥ opt^(2)/γ, so nothing is lost when opt^(2) > 0 (DISPROOF.md)
--   - encoding: runs in polytime, additive valuation and additive costs (no oracle) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program run with noOracle on the explicit input (header, B, item values a_e, item costs b_e), and one fixed polynomial p, chosen before the instance; every run halts within p(|input|) work; reason: the standard explicit encoding of an additive instance in the bit-cost model; the input data must be rational (v = addVal a with a ≥ 0, profiles IsAddProfile b), as every input is
--   - reading: β- and γ-approximation algorithms (left open) → the polytime clause holds for every real β, γ > 1; reason: the source fixes no β, γ; knapsack FPTASs give every factor > 1 in polytime
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.8, p. 28, PDF 29

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 5.8** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.8, p. 28, PDF 29). Taking `λ = 0.125`, and for a suitable
choice of `p`, Algorithm Additive, together with suitable payments, yields a polytime, universally
budget-feasible mechanism for additive valuations and additive costs that achieves `O(1)`
approximation with respect to `OPT_Bench`.

First conjunct (mechanism clauses): for fixed `β, γ ≥ 1` there are `p ∈ [0,1]` and `α > 0` such
that for every instance and all approximation and selection rules, suitable payments make the
mixture universally budget feasible with expected value `≥ α · OPT_Bench`.
Second conjunct (polytime clause): for `β, γ > 1` there are `p`, `α > 0`, one program `P`
(no oracle) and one polynomial `p'` such that on every additive instance given explicitly, `P`
runs Algorithm Additive for some `β`-approximation of `V*₁`, step-3 knapsack rule,
`γ`-approximation of the `opt_i`, minimum-cost rule and payments that satisfy the same
guarantee: every run halts within `p'(|input|)` work and the output has the mixture's law.

**Formalization Note.** `β` (knapsack approximation in step 2) and `γ` (approximation of the
`opt_i` in 2ndOpt-Poly) are the algorithm's fixed parameters; `p` and the constant `α` depend
only on them and are chosen before the instance (`O(1)`). Additive `v ≥ 0`, additive cost classes
(no no-overbidding), `B > 0`; step 3 outputs `∅` when `V₁ = 0` (boundary repair). The polytime
clause asks for every `β, γ > 1` (knapsack FPTASs). -/
theorem theorem_5_8 :
    (∀ β γ : ℝ, 1 ≤ β → 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B →
      ∀ (knap : Split k → Profile n k → ℝ), IsKnapApprox owner C v B β knap →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsAdditiveSel owner C v B (1 / 8) knap sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (tsel : Split k → Profile n k → Fin k → Finset (Fin n)), IsPolyTSel owner C v apx tsel →
      ∃ pay : Split k × Bool × Split k → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner v B knap sel apx tsel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner v B knap sel apx tsel)
              pay).expValue v c) ∧
    (∀ β γ : ℝ, 1 < β → 1 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) → ∀ (B : ℚ), 0 < B →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C (addVal a) (B : ℝ) β knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsAdditiveSel owner C (addVal a) (B : ℝ) (1 / 8) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C (addVal a) (B : ℝ) γ apx ∧
      ∃ tsel : Split k → Profile n k → Fin k → Finset (Fin n),
        IsPolyTSel owner C (addVal a) apx tsel ∧
      ∃ pay : Split k × Bool × Split k → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (additiveProb p) (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner (addVal a) (B : ℝ) c ≤
            (FinMixMech.ofRules (additiveProb p)
              (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel) pay).expValue (addVal a) c) ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p'.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.ofRules (additiveProb p)
              (additiveAlloc owner (addVal a) (B : ℝ) knap sel apx tsel) pay) c) := by sorry

end MultidimBFM
