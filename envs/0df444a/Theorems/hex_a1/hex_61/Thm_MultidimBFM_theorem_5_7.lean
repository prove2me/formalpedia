-- Prove2me | Theorems.hex_a1.hex_61.Thm_MultidimBFM_theorem_5_7
-- name    : MultidimBFM.theorem_5_7
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:42:16.398589+00:00
-- url     : https://prove2.me/theorems/a1615f35-0c10-53b8-9cb1-f9be4be26f1f
-- title:
--   Theorem 5.7 — 2ndOpt-Poly is polytime, universally BF and w.p. ≥ 1/4 returns value ≥ opt^(2)/(2γ) (corrected: no output at Val ≤ 0)
-- statement:
--   For an additive valuation $v\ge0$, classes of additive cost functions (no no-overbidding), $B>0$, any $\gamma\ge1$, any $\gamma$-approximation rule for the $\mathrm{opt}_i$ and any minimum-cost rule for the $T^*_i$: Mechanism 2ndOpt-Poly is universally budget feasible, and for every $c\in C$, with probability at least $1/4$ over the split it returns a set $\hat S$ with $v(\hat S)\ge\mathrm{opt}^{(2)}/(2\gamma)$.
--
--   **Polytime clause.** For every $\gamma>1$ there are one program $P$ (no oracle) and one polynomial $p$ such that for every additive instance given explicitly (rational item values $a_e\ge0$, rational $B>0$, rational item costs $b_e$) with additive cost classes, there are a $\gamma$-approximation rule for the $\mathrm{opt}_i$ and a minimum-cost rule $T^*_i$ (to which the mechanism clauses apply) such that $P$ runs 2ndOpt-Poly with them: every run halts within $p(|\text{input}|)$ work and the output list has the law of the mechanism under the uniform split.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: additive costs → C_i ⊆ additive cost functions of player i; reason: the theorem holds for every such class
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: opt′_i, a γ-approximation to opt_i → any rule apx i (c_i) with opt_i/γ ≤ opt′_i ≤ opt_i, reading only player i’s report, for any γ ≥ 1; reason: the subroutine is any γ-approximation algorithm run on player i’s report
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: Val = max_{i ∈ N₁} opt′_i used as a divisor for every value → no output (and no payment) when Val ≤ 0; reason: the weights ⌈2n v_e/Val⌉ and M⁽¹⁾’s price Val/(2B) divide by Val; Val = 0 happens when N₁ = ∅; the value bound is proved on the event where the second-best player is in N₁, where Val ≥ opt^(2)/γ, so nothing is lost when opt^(2) > 0 (DISPROOF.md)
--   - encoding: opt^(2), the second-largest opt_i value → optSecond = max over pairs i ≠ j of min(opt_i, opt_j); 0 when k = 1; reason: equal to max_{i ≠ i*} opt_i for every maximizer i*; for k = 1 there is no second value and 0 makes the bound trivially true, as the paper notes (OPT_Bench = 0 there)
--   - correction: pay B to î → pay B to î only when T*_î ≠ ∅; reason: T*_î = ∅ is possible only for n = 0 (wt(∅) = 0 ≥ n); paying B for ∅ would violate NPT
--   - encoding: runs in polytime, additive valuation and additive costs (no oracle) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program run with noOracle on the explicit input (header, B, item values a_e, item costs b_e), and one fixed polynomial p, chosen before the instance; every run halts within p(|input|) work; reason: the standard explicit encoding of an additive instance in the bit-cost model; the input data must be rational (v = addVal a with a ≥ 0, profiles IsAddProfile b), as every input is
--   - reading: opt′_i, a γ-approximation to opt_i (algorithm and γ left open) → the polytime clause holds for every real γ > 1; reason: the source fixes no γ; a knapsack FPTAS gives every factor γ > 1 in polytime (γ = 1 would be exact knapsack)
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.7, p. 28, PDF 29

import Mathlib
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 5.7** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.7, p. 28, PDF 29). Mechanism 2ndOpt-Poly is a polytime,
universally budget-feasible mechanism that with probability at least `1/4` returns a set `Ŝ` with
`v(Ŝ) ≥ opt^(2)/(2γ)`, where `opt^(2)` is the second-largest `opt_i` value.

First conjunct (mechanism clauses): for every `γ ≥ 1`, every `γ`-approximation rule for the
`opt_i` and every minimum-cost rule `T*_i`, the mechanism is universally budget feasible and the
value event has probability `≥ 1/4` over the split.
Second conjunct (polytime clause): for every `γ > 1` there are one program `P` (no
oracle) and one polynomial `p` such that on every additive instance given explicitly, `P` runs
2ndOpt-Poly for some `γ`-approximation rule and some minimum-cost rule (to which the first
conjunct applies): every run halts within `p(|input|)` work and the output (`1_Ŝ`, payments) has
the law of the mechanism under the uniform split.

**Formalization Note.** Additive valuation `v ≥ 0`, classes of additive cost functions (no
no-overbidding), `B > 0`. Boundary conventions of `polyMech` (no output when `Val ≤ 0`; no payment
for `T* = ∅`). The paper leaves the `γ`-approximation algorithm open; the polytime clause asks for
every real `γ > 1` (a knapsack FPTAS gives one; `γ = 1` would be exact knapsack). -/
theorem theorem_5_7 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → IsAdditive v →
      ∀ (B : ℝ), 0 < B → ∀ (γ : ℝ), 1 ≤ γ →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (tsel : Split k → Profile n k → Fin k → Finset (Fin n)), IsPolyTSel owner C v apx tsel →
      (FinMixMech.mk uniformSplit (polyMech owner v B apx tsel)).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c → 1 / 4 ≤ splitProb (fun ω =>
          optSecond owner v B c / (2 * γ) ≤ v ((polyMech owner v B apx tsel ω).alloc c))) ∧
    (∀ γ : ℝ, 1 < γ → ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      (∀ i, C i ⊆ additiveCostClass owner i) →
      ∀ (a : Fin n → ℚ), (∀ e, 0 ≤ a e) → ∀ (B : ℚ), 0 < B →
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C (addVal a) (B : ℝ) γ apx ∧
      ∃ tsel : Split k → Profile n k → Fin k → Finset (Fin n),
        IsPolyTSel owner C (addVal a) apx tsel ∧
        ∀ c, InClass C c → ∀ b : Fin n → ℚ, IsAddProfile owner b c →
          RealizesMix P noOracle (additiveInput owner B a b)
            (p.eval (listBits (additiveInput owner B a b)))
            (FinMixMech.mk uniformSplit (polyMech owner (addVal a) (B : ℝ) apx tsel)) c) := by sorry

end MultidimBFM
