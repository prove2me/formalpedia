-- Prove2me | Theorems.hex_81.hex_2c.Thm_MultidimBFM_theorem_5_6
-- name    : MultidimBFM.theorem_5_6
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:20.7216+00:00
-- url     : https://prove2.me/theorems/812c2f67-c68a-5132-a44d-e78c3d2e761f
-- title:
--   Theorem 5.6 — XOS-Gen (λ = 1/2, p = 128/145) is universally budget feasible with expected value ≥ OPT_Bench/145 (corrected: ∅ at V₁ = 0; 2ndOpt never pays for ∅)
-- statement:
--   For every instance — $k\ge1$ players owning the items $\mathrm{Fin}\,n$, public classes $C_i$ of monotone normalized cost functions (no no-overbidding), a nonnegative XOS valuation $v$ (not necessarily monotone) and a budget $B>0$ — and for every choice of the step-3 constrained-demand answer and of the 2ndOpt argmin, Algorithm XOS-Gen with $\lambda=1/2$ and $p=128/145$, together with suitable payments, is a universally budget-feasible mechanism: there are payment rules, one for every random outcome (split, coin) and depending only on the reports, such that every outcome is truthful, IR, NPT and pays at most $B$ on $C$, and for every $c\in C$
--   $$\mathbb E[v(f(c))]\ \ge\ \tfrac{1}{145}\,\mathrm{OPT}_{Bench}(v,B,c).$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: randomized mechanism (random player split, coin) together with suitable payments → FinMixMech over the finite outcome space with the algorithm’s probabilities and an existentially quantified payment rule for every outcome, a function of the reported profile; reason: the algorithm draws finitely many random bits; universal budget feasibility = every outcome of positive probability is a deterministic budget-feasible mechanism
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: step 3 with price κ = λV₁/B for every V₁ ≥ 0 → step 3 outputs ∅ (no payment) when V₁ = 0; reason: at V₁ = 0 (e.g. N₁ = ∅, probability 2^{-k}) κ = 0: the printed VCG payment (1/κ)(…) is undefined and step 3 ignores costs (an item with v(e) = 0 and c(e) > B may be selected, and no payment is then both IR and within budget); the value analysis only uses v(S*) ≥ λV₁/2 − opt^(2), which ∅ meets at V₁ = 0 (DISPROOF.md)
--   - correction: Mechanism 2ndOpt pays B to î also when Ŝ = ∅ → Ŝ = ∅ is chosen whenever ∅ ∈ ⋃_i S_i, and then nothing is paid; reason: for v ≡ 0, ∅ ∈ S_k is a minimum-cost set and the printed payment B violates no positive transfers; the repaired rule is truthful, IR, NPT and coincides with the printed one when ∅ ∉ ⋃_i S_i (DISPROOF.md)
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.6, p. 25, PDF 26

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen

namespace MultidimBFM

/-- **Theorem 5.6** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.6, p. 25, PDF 26). Taking `λ = 1/2` and `p = 128/145` in
Algorithm XOS-Gen, together with suitable payments, we obtain a universally budget-feasible
mechanism that obtains expected value at least `OPT_Bench(v, B, c)/145`.

For every instance — `k ≥ 1` players owning the items `Fin n` through `owner`, public classes
`C_i` of monotone normalized cost functions (no no-overbidding), a nonnegative XOS valuation `v`
(not necessarily monotone), a budget `B > 0` — and every choice of the argmax in step 3 and of
the argmin in Mechanism 2ndOpt, there are payments for every random outcome such that the
resulting finite mixture is universally budget feasible on `C` and has expected value at least
`OPT_Bench(v, B, c)/145` on every `c ∈ C`.

**Formalization Note.** The random outcome is (split, coin) with probability
`2^{-k} · (p or 1 − p)` (`coinProb`). Payments may depend on the outcome and the reported profile
only. Step 3 outputs `∅` when `V₁ = 0` and 2ndOpt never pays for `∅` (boundary repairs, see
`Def_MultidimBFM_XOSGen` and `Def_MultidimBFM_SecondOpt`). XOS is the published
`CompDesignBFM.IsXOS` (real clauses of any sign) plus `v ≥ 0`. -/
theorem theorem_5_6 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (B : ℝ) (hB : 0 < B)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (sel2 : Profile n k → Fin k × Finset (Fin n)) (hsel2 : IsSecondOptSel owner C v B sel2) :
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).IsUniversallyBF
          owner C B ∧
      ∀ c, InClass C c →
        optBench owner v B c / 145 ≤
          (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).expValue v c := by sorry

end MultidimBFM
