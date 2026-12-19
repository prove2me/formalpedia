-- Prove2me | Theorems.hex_4b.hex_0f.Thm_MultidimBFM_theorem_4_14
-- name    : MultidimBFM.theorem_4_14
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:29.122046+00:00
-- url     : https://prove2.me/theorems/4b0f1114-f920-54a7-ba3f-e5d37083e621
-- title:
--   Theorem 4.14 — modified XOS-UniBF (λ = 2/5, p = 14/15), superadditive costs, no-overbidding: universally BF with ratio 100, polytime with a constrained demand oracle (corrected: ∅ at zero cap)
-- statement:
--   Under no-overbidding, for a nonnegative XOS valuation, classes of monotone normalized superadditive cost functions and $B>0$, the modified Algorithm XOS-UniBF ($V_1=\mathrm{LP}^*_1$, step 3 with cap and price based on $\lambda V_1+v_{\max}$) with $\lambda=2/5$, $p=14/15$, any $e^*$ and any step-3 answer, together with suitable payments, is universally budget feasible with approximation ratio $100$: expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/100$ on every $c\in C$.
--
--   **Polytime clause.** There are one oracle program $P$ and one polynomial $p$ such that for every instance as above (with rational $B$) and every local family of correct constrained-demand oracles, there are $e^*$, a step-3 rule and payments for which the mechanism clauses hold and $P$ runs that mixture: on every report $c\in C$ with rational data of bit length $\le\sigma$, every run halts within $p(\sigma+|\text{input}|)$ work and the output list ($\mathbf 1_S$ followed by the $k$ payments) has the law of the mixture over (split, coin).
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: superadditive costs → every member of every C_i is superadditive (on disjoint sets); reason: the paper’s class; then c = Σ_i c_i(· ∩ G_i) is superadditive
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: e* = argmax_{e ∈ U} v(e) (§4.3) → any estar : Fin n with IsTopItem v estar; reason: ties open; e* exists exactly when U ≠ ∅, and for U = ∅ every mechanism outputs ∅ and the claim is empty
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: step 3 with price (λV₁ + v_max)/B for every value of the cap → step 3 outputs ∅ when λV₁ + v_max = 0; reason: the price is 0 there and the VCG payments are undefined (as at V₁ = 0 for XOS-Gen); then v_max = 0 and the value bound needs nothing from S* (DISPROOF.md)
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a constrained demand oracle (in addition to a value oracle, p. 11) → IsCDemandOracleFamily: the ports of IsDemandOracleFamily plus port 3 (argmax of v − κc over {S ⊆ A : v(S) ≤ Val}); reason: a constrained demand oracle with a cap above every value is a demand oracle, so offering port 0 adds no power
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.14, p. 21, PDF 22

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 4.14** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 4.14, p. 21, PDF 22). Taking `λ = 2/5` and `p = 14/15` in the
modified Algorithm XOS-UniBF (`V₁ = LP*₁`, step 3 with cap and price based on `λV₁ + v_max`),
together with suitable payments, we obtain a universally budget-feasible mechanism for
superadditive costs with approximation ratio `100` that runs in polytime given a constrained
demand oracle.

First conjunct (mechanism clauses): for every `e*` and step-3 rule there are payments making the
mixture universally budget feasible with expected value `≥ OPT_Bench/100`.
Second conjunct (polytime clause): one oracle program `P` and one polynomial `p` such that on every
instance, with any local family of correct constrained-demand oracles, `P` runs the mechanism (for
some `e*`, step-3 rule and payments for which the mechanism clauses hold): on every rational
report `c ∈ C` every run halts within `p(σ + |input|)` work and the output (`1_S`, payments) has
the mixture's law.

**Formalization Note.** Setting of §4.3: XOS valuation `v ≥ 0`, cost classes of monotone
normalized superadditive cost functions with no-overbidding, `B > 0` (rational in the polytime
clause); step 3 outputs `∅` when `λV₁ + v_max = 0` (boundary repair). Ratio `100` means expected
value at least `OPT_Bench/100` on every input. The random outcome (split, coin) has probability
`coinProb (14/15)`. Machine and oracles: `Def_MultidimBFM_Oracles`, `Def_MultidimBFM_OracleMechs`. -/
theorem theorem_4_14 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsSuperUniBFSel owner C v B (2 / 5) estar sel →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v B (2 / 5) sel estar)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 100 ≤
            (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v B (2 / 5) sel estar)
              pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsSuperUniBFSel owner C v (B : ℝ) (2 / 5) estar sel ∧
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (14 / 15)) (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 100 ≤
            (FinMixMech.ofRules (coinProb (14 / 15))
              (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (coinProb (14 / 15))
              (superUniBFAlloc owner v (B : ℝ) (2 / 5) sel estar) pay) c) := by sorry

end MultidimBFM
