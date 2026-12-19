-- Prove2me | Theorems.hex_da.hex_c8.Thm_MultidimBFM_theorem_8_1
-- name    : MultidimBFM.theorem_8_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:42.773484+00:00
-- url     : https://prove2.me/theorems/dac8cabc-535d-5a44-8515-56023a64cba8
-- title:
--   Theorem 8.1 — subadditive v, superadditive costs: a polytime (2 + ε)-approximation of OPT_Alg with demand oracles (corrected: superadditivity inequality direction)
-- statement:
--   For every fixed $\varepsilon>0$ there are a deterministic oracle program $P$ and a polynomial $p$ such that for every instance with a subadditive valuation $v\ge0$, monotone normalized superadditive player costs $c$ (values rational of bit length $\le\sigma$), every rational budget $B>0$ and every correct oracle, $P$ on input $(n,k,\sigma,\mathrm{owner},B)$ halts with work at most $p(\text{size})$ and outputs a set $T$ with
--   $$c(T)\le B\qquad\text{and}\qquad\mathrm{OPT}_{Alg}(v,B,c)\le(2+\varepsilon)\,v(T).$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: polytime given a demand oracle for C → a fixed deterministic program of the published oracle RAM and a fixed polynomial p: every run halts with work ≤ p(σ + bit length of the input), for every correct oracle; reason: the paper names no model; bit-cost RAM with an oracle port is the standard meaning of polynomial time with oracle access
--   - generalization: a demand oracle for the class C (any price function q ∈ C), plus the value oracle of p. 11 → the demand port answers only for the price function q = c of the instance (scaled by κ, restricted to subsets of A); value port for v; cost port for c_i; reason: less oracle power for the algorithm makes the claim stronger; the cost functions are part of the input (v, B, c), so a cost port is how a program reads them
--   - encoding: v : 2^U → ℝ₊, c_i ∈ ℝ₊^{2^{G_i}}, B, κ, Val real → rational values of bit length ≤ σ (σ is part of the input); B, κ, Val rational; reason: running time is measured in the encoding length of the numbers, which needs finite (rational) data
--   - encoding: "we can obtain a (2+ε)-approximation" → for every ε > 0, a program (depending on ε) returning a budget-feasible set T with OPT_Alg ≤ (2 + ε) v(T); reason: §8.1 defines the problem as approximately computing OPT_Alg = max{v(S) : c(S) ≤ B} and the proof returns such a set (enumeration of the ≤ 1/ε heavy items makes the degree depend on ε)
--   - correction: c superadditive, "i.e., c satisfies c(S ∪ T) ≤ c(S) + c(T)" (p. 35) → every c_i superadditive on disjoint sets (IsSuperadditive), with the standing monotone normalized costs; reason: p. 35 prints the subadditive inequality by mistake; the proof uses c(S*) ≥ c(T′) + c(S* − T′) and "at most 1/ε elements with c(e) ≥ εB", i.e. superadditivity
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 8.1, p. 35, PDF 36; proof, p. 36, PDF 37

import Mathlib
import Definitions.hex_97.hex_52.Def_MultidimBFM_Oracles

namespace MultidimBFM

open Finset SantaClausNSW.MaxMin

/-- Theorem 8.1 (p. 35, PDF 36): for subadditive `v` and superadditive costs, `OPT_Alg` can be
`(2 + ε)`-approximated in polynomial time with demand oracles. For every fixed `ε > 0` a
deterministic oracle program outputs (as an indicator list) a set `T` with `c(T) ≤ B` and
`OPT_Alg(v, B, c) ≤ (2 + ε) v(T)`, within work polynomial in `σ` plus the input length. -/
theorem theorem_8_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Program, IsDeterministic P ∧ ∃ p : Polynomial ℕ,
      ∀ (n k : ℕ) (owner : Fin n → Fin k) (σ : ℕ) (v : Finset (Fin n) → ℝ) (c : Profile n k)
        (B : ℚ) (O : Oracle),
        (∀ S, 0 ≤ v S) → IsSubadditive v →
        (∀ i, IsCostFn owner i (c i) ∧ IsSuperadditive (c i)) → 0 < B →
        IsRatInstance σ v c → IsInstanceOracle owner v c O →
        HaltsWithin P O (optAlgInput owner σ B) (p.eval (instSize σ (optAlgInput owner σ B))) ∧
        AllOutputs P O (optAlgInput owner σ B) (p.eval (instSize σ (optAlgInput owner σ B)))
          (fun l => totalCost owner c (decSetAt n l 0) ≤ (B : ℝ) ∧
            optAlg owner v (B : ℝ) c ≤ (2 + ε) * v (decSetAt n l 0)) := by sorry

end MultidimBFM
