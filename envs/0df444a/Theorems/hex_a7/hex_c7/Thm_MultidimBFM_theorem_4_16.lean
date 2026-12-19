-- Prove2me | Theorems.hex_a7.hex_c7.Thm_MultidimBFM_theorem_4_16
-- name    : MultidimBFM.theorem_4_16
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:06.359745+00:00
-- url     : https://prove2.me/theorems/a7c7838f-9f18-5b01-ba63-6bc9918ca8f5
-- title:
--   Theorem 4.16 — additive v and costs, no-overbidding: a polytime mechanism (the scaled-knapsack mechanism) with ratio 272 (corrected: ∅ at v_max = 0)
-- statement:
--   Under no-overbidding, for an additive valuation $v\ge0$, classes of additive cost functions and $B>0$, the mechanism of the proof ($V_1=\mathrm{LP}^*_1$, $B_{new}=n\lambda V_1/v_{\max}+n$, $w_e=\lceil nv(e)/v_{\max}\rceil$, $u'_e=w_e-\frac{B_{new}+n}{B}c(e)$, $S^*$ an optimal knapsack solution over $U_2$ with capacity $B_{new}+n$, $\lambda=1/2$, $p=12/17$, any $e^*$), together with suitable payments, is a universally budget-feasible mechanism with expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/272$ on every $c\in C$.
--
--   **Polytime clause.** There are one program $P$ (no oracle) and one polynomial $p$ such that for every additive instance given explicitly (rational item values $a_e\ge0$, rational $B>0$, rational item costs $b_e$), with additive cost classes and no-overbidding, there are $e^*$, an optimal knapsack rule and payments for which the mechanism clauses hold and $P$ runs that mixture: every run halts within $p(|\text{input}|)$ work and the output list has the mixture's law.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive costs → C_i ⊆ additive cost functions of player i (nonnegative item costs); reason: the theorem holds for every such class, in particular for all additive costs
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: e* = argmax_{e ∈ U} v(e) (§4.3) → any estar : Fin n with IsTopItem v estar; reason: ties open; e* exists exactly when U ≠ ∅, and for U = ∅ every mechanism outputs ∅ and the claim is empty
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - generalization: there is a mechanism with ratio 272 → the named mechanism of the proof has ratio 272; reason: the witness implies the existential statement
--   - correction: w_e = ⌈n v(e)/v_max⌉ for every v_max → the S* branch outputs ∅ when v_max = 0; reason: w_e and B_new divide by v_max; v_max = 0 forces v ≡ 0 for additive v ≥ 0, so OPT_Bench = 0 and nothing is lost (DISPROOF.md)
--   - encoding: runs in polytime, additive valuation and additive costs (no oracle) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program run with noOracle on the explicit input (header, B, item values a_e, item costs b_e), and one fixed polynomial p, chosen before the instance; every run halts within p(|input|) work; reason: the standard explicit encoding of an additive instance in the bit-cost model; the input data must be rational (v = addVal a with a ≥ 0, profiles IsAddProfile b), as every input is
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.16, p. 22, PDF 23

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 4.16** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 4.16, p. 22, PDF 23). There is a polytime mechanism for
additive valuations and additive costs that achieves approximation ratio `272` with respect to
`OPT_Bench`.

First conjunct (mechanism clauses): the mechanism of the proof (scaled knapsack with
`B_new = nλV₁/v_max + n`, `w_e = ⌈n v(e)/v_max⌉`, `λ = 1/2`, `p = 12/17`), with suitable payments,
is universally budget feasible and has expected value at least `OPT_Bench/272`, for every `e*` and
every optimal knapsack rule.
Second conjunct (polytime clause): one program `P` (no oracle) and one polynomial `p` such that on
every additive instance given explicitly (item values `a_e`, budget `B`, item costs `b_e`), `P`
runs that mechanism (for some `e*`, knapsack rule and payments for which the mechanism clauses
hold): every run halts within `p(|input|)` work and the output (`1_S`, payments) has the
mixture's law.

**Formalization Note.** Setting of §4.3: additive valuation `v ≥ 0`, classes of additive cost
functions with no-overbidding, `B > 0`; the `S*` branch outputs `∅` when `v_max = 0` (`w_e`
divides by `v_max`; then `v ≡ 0`). In the polytime clause the data are rational (`v = addVal a`,
`a ≥ 0`, profiles `IsAddProfile b`), as an input must be. The witness mechanism of the proof is
named, which implies the existential. -/
theorem theorem_4_16 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsAlg416Sel owner C v B (1 / 2) estar sel →
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc v estar sel) pay).IsUniversallyBF
            owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 272 ≤
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc v estar sel) pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∃ estar : Fin n, IsTopItem (addVal a) estar ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsAlg416Sel owner C (addVal a) (B : ℝ) (1 / 2) estar sel ∧
      ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner (addVal a) (B : ℝ) c / 272 ≤
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
              pay).expValue (addVal a) c) ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.ofRules (coinProb (12 / 17)) (alg416Alloc (addVal a) estar sel)
              pay) c) := by sorry

end MultidimBFM
