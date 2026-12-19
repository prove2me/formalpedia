-- Prove2me | Theorems.hex_88.hex_12.Thm_MultidimBFM_theorem_5_10
-- name    : MultidimBFM.theorem_5_10
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:40.742067+00:00
-- url     : https://prove2.me/theorems/8812a256-d020-5cd0-ab9d-911608320c2f
-- title:
--   Theorem 5.10 — M⁽¹⁾ᵢ, M⁽²⁾ᵢ are budget feasible, run in polytime with a constrained demand oracle, one gets Val/8, flag 0 gives no gain (corrected: Val > 0)
-- statement:
--   For a nonnegative XOS valuation, monotone normalized cost classes, $B>0$, any player $i$ and any target $\mathrm{Val}>0$ (any constrained-demand and argmin answers): $M^{(1)}_i$ and $M^{(2)}_i$ are budget feasible (output in $G_i$, truthful, IR, NPT, payment $\le B$), and
--   (a) if $\mathrm{opt}_i\ge\mathrm{Val}$ and $c_i$ is superadditive, at least one of them obtains value at least $\mathrm{Val}/8$;
--   (b) if $M^{(j)}_i$ sets $\mathrm{flag}_i=0$ under truthful reporting ($j=1,2$), player $i$ cannot obtain positive utility by any report.
--
--   **Polytime clause.** There are two deterministic oracle programs $P_1,P_2$ and one polynomial $p$ such that for every instance as above (rational $B>0$) and every local family of correct constrained-demand oracles, there are rules for $M^{(1)}$ and $M^{(2)}$ meeting their specifications (to which the first part applies) such that, for every player $i$, rational $\mathrm{Val}>0$ and report $c\in C$ with rational data of bit length $\le\sigma$, the runs of $P_1$ and $P_2$ on input $(B,i,\mathrm{Val})$ with the oracle of $c$ halt within $p(\sigma+|\text{input}|)$ work and output $\mathbf 1_S$, the payment and the flag of $M^{(1)}_i$, resp. $M^{(2)}_i$, on $c_i$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: any parameter Val ∈ ℝ₊ → 0 < Val; reason: at Val = 0, M⁽¹⁾ᵢ returns T*_i (objective v(T*) ≥ 0 = Val/8) with payment −B/4 < 0, violating IR (DISPROOF.md); every use has Val > 0
--   - reading: M⁽²⁾ᵢ step 2: "If c_i(e) ≤ B, return T*_i" → if c_i(e*_i) ≤ B return {e*_i}; ∅ and flag 0 when no e ∈ G_i has v(e) ≥ Val/8; reason: typo: e and T*_i stand for e*_i (step 1, and the proof "M⁽²⁾ᵢ obtains value at least Val/8"); the argmin over an empty set is undefined
--   - encoding: flag_i set to 0 by M⁽ʲ⁾ᵢ; player i cannot obtain positive utility by lying → flag of the true report is false → utility of every report c′_i ∈ C_i is ≤ 0; reason: the same statement for the single-player mechanism
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a constrained demand oracle (in addition to a value oracle, p. 11) → IsCDemandOracleFamily: the ports of IsDemandOracleFamily plus port 3 (argmax of v − κc over {S ⊆ A : v(S) ≤ Val}); reason: a constrained demand oracle with a cap above every value is a demand oracle, so offering port 0 adds no power
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - encoding: Val ∈ ℝ₊ a parameter of the single-player mechanisms → in the polytime clause Val is a rational input, Val > 0; reason: an input is rational; Val > 0 is the corrected range of the first part
--   - reading: the mechanisms run in polytime → deterministic programs P₁, P₂ given the oracle of the whole reported profile output (1_S, payment, flag) of M⁽¹⁾ᵢ, M⁽²⁾ᵢ on c_i for some rules meeting the specifications; reason: the single-player mechanisms make no random choice; by locality the answers to questions over subsets of G_i depend only on c_i, so the realized rules are functions of c_i
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.10, p. 30, PDF 31

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 5.10** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.10, p. 30, PDF 31; corrected: `Val > 0`). For any player
`i`, and any parameter `Val > 0`, mechanisms `M⁽¹⁾ᵢ` and `M⁽²⁾ᵢ` are budget-feasible, run in
polytime given a constrained demand oracle, and
(a) if `opt_i ≥ Val` and `c_i` is superadditive, then at least one of them obtains value at least
`Val/8`; (b) if `flag_i` is set to `0` by `M⁽ʲ⁾ᵢ` for any `j`, player `i` cannot obtain positive
utility by lying.

First conjunct: budget feasibility, (a) and (b), for every constrained-demand and argmin rule.
Second conjunct (polytime clause): two deterministic oracle programs `P₁`, `P₂` and one polynomial
`p` such that on every instance, with any local family of correct constrained-demand oracles,
`P₁` and `P₂` run `M⁽¹⁾ᵢ` and `M⁽²⁾ᵢ` for some rules meeting the specifications (to which the
first conjunct applies): for every player `i`, rational `Val > 0` and rational report `c ∈ C`,
every run on input `(B, i, Val)` with the oracle of `c` halts within `p(σ + |input|)` work and
outputs `1_S`, the payment and the flag of the mechanism on `c_i`.

**Formalization Note.** XOS valuation `v ≥ 0`, monotone normalized cost classes, `B > 0`. The
printed `Val ∈ ℝ₊` admits `Val = 0`, where `M⁽¹⁾ᵢ` pays `−B/4` and violates IR (DISPROOF.md), so
`Val > 0` is added. Budget feasibility of a single-player mechanism is `SingleMech.IsBF` (output
in `G_i`, truthful, IR, NPT, payment `≤ B`). A program is given the oracle of a whole report
profile; by locality its answers on subsets of `G_i` depend only on `c_i`. -/
theorem theorem_5_10 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∀ (i : Fin k) (Val : ℝ), 0 < Val →
      (mechM1 v B m1sel i Val).IsBF owner i (C i) B ∧
        (mechM2 owner v B m2sel i Val).IsBF owner i (C i) B ∧
        (∀ ci ∈ C i, Val ≤ optOf owner v B i ci → IsSuperadditive ci →
          Val / 8 ≤ v ((mechM1 v B m1sel i Val).alloc ci) ∨
            Val / 8 ≤ v ((mechM2 owner v B m2sel i Val).alloc ci)) ∧
        (∀ j : Bool, ∀ ci ∈ C i, (mechMj owner v B m1sel m2sel j i Val).flag ci = false →
          ∀ ci' ∈ C i, (mechMj owner v B m1sel m2sel j i Val).pay ci' -
            ci ((mechMj owner v B m1sel m2sel j i Val).alloc ci') ≤ 0)) ∧
    (∃ P₁ P₂ : Program, IsDeterministic P₁ ∧ IsDeterministic P₂ ∧ ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
        ∀ (i : Fin k) (Val : ℚ), 0 < Val → ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSingle P₁ (orc c) (singleInput owner σ B i Val)
              (p.eval (instSize σ (singleInput owner σ B i Val)))
              (mechM1 v (B : ℝ) m1sel i (Val : ℝ)) (c i) ∧
            RealizesSingle P₂ (orc c) (singleInput owner σ B i Val)
              (p.eval (instSize σ (singleInput owner σ B i Val)))
              (mechM2 owner v (B : ℝ) m2sel i (Val : ℝ)) (c i)) := by sorry

end MultidimBFM
