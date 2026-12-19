-- Prove2me | Theorems.hex_52.hex_e4.Thm_MultidimBFM_theorem_5_11_v3
-- name    : MultidimBFM.theorem_5_11_v3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:08:53.737769+00:00
-- url     : https://prove2.me/theorems/52e43b34-9bad-595a-b8a9-8f2fd7561f4c
-- title:
--   Theorem 5.11 — modified XOS-Gen with 2ndOpt-CDemd, superadditive costs: universally BF, O(1)-approx., polytime (corrected: monotone v; ∅ at V₁ = 0; no output at Val ≤ 0; approximate step 2)
-- statement:
--   For every $\gamma\ge1$ there are $p\in[0,1]$ and $\alpha>0$ (depending only on $\gamma$) such that for every instance with a nonnegative monotone XOS valuation, classes of monotone normalized superadditive cost functions (no no-overbidding) and $B>0$, every $\gamma$-approximation rule for the $\mathrm{opt}_i$ and all selection rules, the modified Algorithm XOS-Gen with $\lambda=0.5$ and this $p$, together with suitable payments, is universally budget feasible with expected value at least $\alpha\cdot\mathrm{OPT}_{Bench}(v,B,c)$ on every $c\in C$.
--
--   **Polytime clause (corrected).** For every $\gamma>2$ there are $p\in[0,1]$, $\alpha>0$, one oracle program $P$ and one polynomial $p'$ such that for every instance with a monotone valuation and superadditive cost classes (rational $B>0$) and every local family of correct constrained-demand oracles, there are a $\gamma$-approximation $V_1$ of $V^*_1$ reading only $N_1$'s reports, a step-3 rule (constrained demand with cap $\lambda V_1$ and price $\lambda V_1/B$), a $\gamma$-approximation rule for the $\mathrm{opt}_i$, rules for $M^{(1)}$, $M^{(2)}$ and payments such that the modified XOS-Gen with this approximate step 2 is universally budget feasible with expected value $\ge\alpha\cdot\mathrm{OPT}_{Bench}$ and $P$ runs it: on every report $c\in C$ with rational data of bit length $\le\sigma$, every run halts within $p'(\sigma+|\text{input}|)$ work and the output list has the mixture's law. Step 2's exact $V^*_1$ is replaced by its approximation in this clause only (Algorithm Additive and $M2$ make the same replacement); see HARD.md.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: superadditive costs → every member of every C_i is superadditive (on disjoint sets); reason: the paper’s class; then c = Σ_i c_i(· ∩ G_i) is superadditive
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - encoding: opt′_i, a γ-approximation to opt_i → any rule apx i (c_i) with opt_i/γ ≤ opt′_i ≤ opt_i, reading only player i’s report, for any γ ≥ 1; reason: the subroutine is any γ-approximation algorithm run on player i’s report
--   - encoding: O(1)-approximation; suitable p → ∃ p ∈ [0,1], ∃ α > 0 chosen after γ and before the instance; reason: the paper’s p = 1/(1 + 17γ/4) and α = 1/(128 + 544γ) depend only on γ (γ = 2 + ε in the paper)
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
--   - correction: Val = max_{i ∈ N₁} opt′_i used as a divisor for every value → no output (and no payment) when Val ≤ 0; reason: the weights ⌈2n v_e/Val⌉ and M⁽¹⁾’s price Val/(2B) divide by Val; Val = 0 happens when N₁ = ∅; the value bound is proved on the event where the second-best player is in N₁, where Val ≥ opt^(2)/γ, so nothing is lost when opt^(2) > 0 (DISPROOF.md)
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a constrained demand oracle (in addition to a value oracle, p. 11) → IsCDemandOracleFamily: the ports of IsDemandOracleFamily plus port 3 (argmax of v − κc over {S ⊆ A : v(S) ≤ Val}); reason: a constrained demand oracle with a cap above every value is a demand oracle, so offering port 0 adds no power
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - reading: γ = 2 + ε for any ε > 0 (opt′_i, resp. V₁, via §8.1) → the polytime clause holds for every real γ > 2; reason: p. 30: “We can achieve γ = (2 + ε), for any ε > 0, in polytime using a constrained demand oracle; see Section 8.1”
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
--   - correction: all steps of the modified XOS-Gen (step 2: V₁ = V*₁ = max{v(S) : S ⊆ U₁, c(S) ≤ B}, exactly) run in polytime given a constrained demand oracle → the polytime clause runs the modified XOS-Gen with step 2’s V₁ a γ-approximation of V*₁ computed from N₁’s reports (IsKnapApprox, γ > 2, xosGenApxAlloc), with its own p and α > 0; the mechanism clauses keep the exact V*₁; reason: V*₁ is a budgeted maximization (knapsack already for additive v and c) that the paper computes only approximately (Theorem 8.1, factor 2 + ε) and for which it gives no exact polytime method; Algorithm Additive (p. 27, PDF 28, change 1) and M2 (§8.2) make exactly this replacement, and the value analysis only needs V*₁/γ ≤ V₁ ≤ V*₁ (as in the proof of Theorem 5.8); the printed exact-step-2 polytime claim is neither proved nor refuted here (HARD.md)
--   - encoding: the singleton mechanism $M^{(2)}_i$ picks an item only when an eligible one exists (p. 30) → in the polytime clause its selection rule is a total function into the item set, so that clause is stated for instances with at least one item ($n\ge 1$); reason: with $n=0$ no such function exists, while every other hypothesis holds (zero valuation, empty cost class), which made the previous statement false for a reason unrelated to the mechanism; the mechanism clauses are unchanged (they quantify over all rules, hence hold vacuously when $n=0$)
--   - correction: XOS valuation, non-monotone allowed (p. 10) → $v$ is moreover monotone, in both clauses; reason: step 3 is the constrained-demand step of XOS-Gen, and the budget bound it relies on (proof of Lemma 4.13, p. 21) uses $S^*-G_i$ as a competitor, which needs $v(S^*-G_i)\le\lambda V_1$; this holds for monotone $v$ and can fail otherwise. The instance that refutes `MultidimBFM.theorem_5_6` (three single-item sellers, $B=1$, $v=\max\{(2,-1,2),(-1,2,2)\}$, costs in $\{0,3/4\}$) has additive, hence superadditive, costs and applies here as well. Excluded: non-monotone XOS valuations
--
--   **Formalization Note.** This statement supersedes `MultidimBFM.theorem_5_11_v2` (itself the replacement of the disproved `MultidimBFM.theorem_5_11`), which allowed non-monotone XOS valuations. The only change is the hypothesis that $v$ is monotone. It has not been proved.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11, p. 31, PDF 32

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 5.11** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.11, p. 31, PDF 32). Taking `λ = 0.5` and suitable `p` in the
modified Algorithm XOS-Gen (2ndOpt replaced by 2ndOpt-CDemd), together with suitable payments, we
obtain a universally budget-feasible mechanism for superadditive costs that runs in polytime given
a constrained demand oracle and achieves `O(1)`-approximation with respect to `OPT_Bench`.

First conjunct (mechanism clauses, step 2 exact `V₁ = V*₁` as printed): for every `γ ≥ 1` there
are `p ∈ [0,1]` and `α > 0` such that, for every instance and all rules, suitable payments make
the mixture universally budget feasible with expected value `≥ α · OPT_Bench`.
Second conjunct (polytime clause, corrected): for every `γ > 2` there are `p`, `α > 0`, one
oracle program `P` and one polynomial `p'` such that on every instance, with any local family of
correct constrained-demand oracles, `P` runs the modified XOS-Gen **with step 2's `V₁` a
`γ`-approximation of `V*₁` computed from `N₁`'s reports** (as in Algorithm Additive and `M2`),
for some approximation rules, step-3 rule, `M⁽¹⁾`/`M⁽²⁾` rules and payments that satisfy the same
guarantee: on every rational report every run halts within `p'(σ + |input|)` work and the output
has the mixture's law.

**Formalization Note.** `γ` is the approximation factor of the `opt'_i` subroutine (the paper
uses `γ = 2 + ε`); `p` and `α` depend only on `γ` and are chosen before the instance. XOS
valuation `v ≥ 0`, classes of monotone normalized superadditive costs (no no-overbidding),
`B > 0`; step 3 outputs `∅` when `V₁ = 0` (boundary repair). The exact `V*₁` of step 2 is a
budgeted maximization that the paper computes only approximately (§8.1, factor `2 + ε`), so the
polytime clause uses the approximate step 2 (see DISPROOF.md).

In the polytime clause the item set is non-empty (`0 < n`): the clause asks for a total singleton rule
`m2sel` with values in the item set, which cannot exist when there are no items. This hypothesis is what
distinguishes this statement from the superseded `MultidimBFM.theorem_5_11`.

**Correction (monotone `v`).** In both clauses `v` is monotone (`IsMonotone v`). Step 3 is the
constrained-demand step of XOS-Gen, and its budget bound (proof of Lemma 4.13, p. 21, PDF 22) uses
`S* − G_i` as a competitor, which needs `v(S* − G_i) ≤ λV₁`; this holds for monotone `v` and can fail
otherwise (see `MultidimBFM.theorem_5_6_v2`). This hypothesis is what distinguishes this statement
from the superseded `MultidimBFM.theorem_5_11_v2`. -/
theorem theorem_5_11_v3 :
    (∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsXOSGenSel owner C v B (1 / 2) sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
              pay).expValue v c) ∧
    (∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < n → 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) γ knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p)
            (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).IsUniversallyBF
            owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner v (B : ℝ) c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p'.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c) := by sorry

end MultidimBFM
