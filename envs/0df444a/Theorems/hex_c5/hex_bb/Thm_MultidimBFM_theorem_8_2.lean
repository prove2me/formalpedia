-- Prove2me | Theorems.hex_c5.hex_bb.Thm_MultidimBFM_theorem_8_2
-- name    : MultidimBFM.theorem_8_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:08.044165+00:00
-- url     : https://prove2.me/theorems/c5bbcfe5-0874-5af1-94ae-7a18e72d0de1
-- title:
--   Theorem 8.2 — no-overbidding: polytime M1 (BF in expectation, demand oracle) and M2 (universally BF, constrained demand oracle) are O(log max|G_i|)-approximations of OPT_Alg (corrected: ∅ at V₁ = 0)
-- statement:
--   Assuming no-overbidding, for nonnegative XOS valuations and $B>0$:
--   (a) there is $C>0$ such that for every instance with monotone normalized cost classes (general costs), mechanism $M1$ (any $e^*$, any optimal LP solutions), with suitable payments, is budget feasible in expectation with $\mathrm{OPT}_{Alg}(v,B,c)\le C(1+\log\zeta)\,\mathbb E[v(f(c))]$, $\zeta=\max_i|G_i|$;
--   (b) for every $\gamma\ge1$ there is $C>0$ such that for every instance with superadditive cost classes, every $\gamma$-approximation rule for $V^*_1$ reading only $N_1$'s reports and all selection rules, mechanism $M2$, with suitable payments, is universally budget feasible with $\mathrm{OPT}_{Alg}(v,B,c)\le C(1+\log\zeta)\,\mathbb E[v(f(c))]$.
--
--   **Polytime clauses.** (a) There are $C>0$, one oracle program and one polynomial such that for every instance as in (a) (rational $B>0$) and every local family of correct demand oracles, there are $e^*$, optimal LP rules and payments for which $M1$ is budget feasible in expectation with $\mathrm{OPT}_{Alg}\le C(1+\log\zeta)\,\mathbb E[v]$, and the program runs that lottery: on every report $c\in C$ with rational data of bit length $\le\sigma$, every run halts within $p(\sigma+|\text{input}|)$ work and the output list has the lottery's law. (b) For every rational $\gamma>2$ the same holds for $M2$ with superadditive cost classes, local families of correct constrained-demand oracles, a $\gamma$-approximation of $V^*_1$ reading only $N_1$'s reports, a step-3 rule and payments making $M2$ universally budget feasible with the same kind of bound.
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
--   - generalization: we can obtain mechanisms M1 and M2 → the named mechanisms M1 and M2 of the proof have the properties; reason: the witnesses imply the existential statement
--   - encoding: O(log max_i |G_i|)-approximation → ∃ C > 0 before every instance (for M2 after the fixed approximation factor γ of V′₁, the paper’s γ = 2 + ε): OPT_Alg ≤ C (1 + log ζ) E[value]; reason: O(·) with a constant; 1 + log ζ avoids log 1 = 0 at ζ = 1
--   - encoding: M1 randomness with payments per outcome → lottery (outcome distribution m1Prob) with an existential payment vector per (report profile, outcome); reason: without loss of generality for budget feasibility in expectation
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a demand oracle (in addition to a value oracle, p. 11) → IsDemandOracleFamily: ports 0 (demand with price function κ·c over subsets of A), 1 (value v(S)) and 2 (cost c_i(S)); reason: the cost functions are the reports, part of the input; values come from the value oracle the paper assumes alongside
--   - encoding: given a constrained demand oracle (in addition to a value oracle, p. 11) → IsCDemandOracleFamily: the ports of IsDemandOracleFamily plus port 3 (argmax of v − κc over {S ⊆ A : v(S) ≤ Val}); reason: a constrained demand oracle with a cap above every value is a demand oracle, so offering port 0 adds no power
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - reading: γ = 2 + ε for any ε > 0 (V′₁ via §8.1) → the polytime clause of (b) holds for every rational γ > 2; reason: M2’s number of levels ⌈log₂((4γ + 2)ζ)⌉ is computed by the program, which needs γ as data; every ε > 0 bounds a rational ε′ ≤ ε, so every achievable 2 + ε is covered
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 8.2, p. 37, PDF 38

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 8.2** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 8.2, p. 37, PDF 38). Assuming no-overbidding, we can obtain
polytime mechanisms `M1` and `M2` for XOS valuations that achieve an `O(log max_i |G_i|)`
-approximation relative to `OPT_Alg`, such that: (a) `M1` is budget-feasible in expectation, works
with general costs, and uses a demand oracle; (b) `M2` is universally budget-feasible, works with
superadditive costs, and uses a constrained demand oracle.

Conjuncts 1–2 (mechanism clauses of (a), (b)): the witness mechanisms of the proof, for every `e*`
and every LP / selection rule (and, for `M2`, every fixed approximation factor `γ ≥ 1` of `V'₁`).
Conjuncts 3–4 (polytime clauses of (a), (b)): one oracle program and one polynomial (for `M2`, for
every rational `γ > 2`, the paper's `γ = 2 + ε` via §8.1) such that on every instance, with any
local family of correct demand (resp. constrained-demand) oracles, the program runs `M1` (resp.
`M2`) for some `e*`, rules and payments satisfying the same guarantees: on every rational report
every run halts within `p(σ + |input|)` work and the output (`1_S`, payments) has the mechanism's
law.

**Formalization Note.** The witness mechanisms of the proof are named (`m1Prob`, `m2Alloc`), which
implies the existential. XOS valuation `v ≥ 0`, no-overbidding, `B > 0` (rational in the polytime
clauses); `V₁ = 0` gives outcome `∅` (boundary repair). `O(log ζ)` is `Cst · (1 + log ζ)` with
`Cst` chosen before every instance (for `M2` it may depend on the fixed factor `γ`). -/
theorem theorem_8_2 :
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → CompDesignBFM.IsXOS v → ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ), IsM1Sel8 owner C v B estar xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (m1Prob owner v B estar xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optAlg owner v B c ≤ Cst * (1 + Real.log (zeta owner)) *
            (LotteryMech.mk (m1Prob owner v B estar xsel) pay).expValue v c) ∧
    (∀ γ : ℝ, 1 ≤ γ → ∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B → ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (knap : Split k → Profile n k → ℝ), IsKnapApprox owner C v B γ knap →
      ∀ (sel : Split k → ℕ → Profile n k → Finset (Fin n)), IsM2Sel8 owner C v B estar knap sel →
      ∃ pay : Split k × Fin (m2Levels owner γ + 1) × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (m2Prob owner γ) (m2Alloc owner v γ estar knap sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optAlg owner v B c ≤ Cst * (1 + Real.log (zeta owner)) *
            (FinMixMech.ofRules (m2Prob owner γ) (m2Alloc owner v γ estar knap sel)
              pay).expValue v c) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → CompDesignBFM.IsXOS v → ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ,
        IsM1Sel8 owner C v (B : ℝ) estar xsel ∧
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay).IsBFInExpectation owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optAlg owner v (B : ℝ) c ≤ Cst * (1 + Real.log (zeta owner)) *
            (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay) c) ∧
    (∀ γ : ℚ, 2 < γ → ∃ Cst : ℝ, 0 < Cst ∧ ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) (γ : ℝ) knap ∧
      ∃ sel : Split k → ℕ → Profile n k → Finset (Fin n),
        IsM2Sel8 owner C v (B : ℝ) estar knap sel ∧
      ∃ pay : Split k × Fin (m2Levels owner (γ : ℝ) + 1) × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optAlg owner v (B : ℝ) c ≤ Cst * (1 + Real.log (zeta owner)) *
            (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
              pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
              pay) c) := by sorry

end MultidimBFM
