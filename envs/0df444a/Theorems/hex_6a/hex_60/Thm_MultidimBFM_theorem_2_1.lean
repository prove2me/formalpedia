-- Prove2me | Theorems.hex_6a.hex_60.Thm_MultidimBFM_theorem_2_1
-- name    : MultidimBFM.theorem_2_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:09.406405+00:00
-- url     : https://prove2.me/theorems/6a6030cc-a650-53d5-956c-3e5f1c9647a6
-- title:
--   Theorem 2.1 — with a demand oracle, BFLP(A) and CDLP(A) are solved exactly in polynomial time (corrected: CDLP sums over S ⊆ A)
-- statement:
--   (a) There are a deterministic oracle program $P$ and a polynomial $p$ such that for every instance ($n$ items, $k$ players, owners, values $v\ge0$, monotone normalized player costs $c$, all rational of bit length $\le\sigma$), every rational $B\ge0$, every $A\subseteq U$ and every correct oracle, $P$ on input $(n,k,\sigma,\mathrm{owner},B,\mathbf 1_A)$ halts with work at most $p(\text{size})$ and outputs a sparse vector $x$ that is an optimal solution of
--   $$\max\sum_{S\subseteq A}v(S)x_S\quad\text{s.t.}\quad\sum_{S\subseteq A}c(S)x_S\le B,\ \ \sum_{S\subseteq A}x_S\le1,\ \ x\ge0.\qquad(\mathrm{BFLP}(A))$$
--   (b) Likewise for every rational $\kappa\ge0$ and $\mathrm{Val}\ge0$, a deterministic oracle program outputs, in polynomial time, an optimal solution of
--   $$\max\sum_{S\subseteq A}\big(v(S)-\kappa c(S)\big)x_S\quad\text{s.t.}\quad\sum_{S\subseteq A}v(S)x_S\le\mathrm{Val},\ \ \sum_{S\subseteq A}x_S\le1,\ \ x\ge0.\qquad(\mathrm{CDLP}(A))$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: polytime given a demand oracle for C → a fixed deterministic program of the published oracle RAM and a fixed polynomial p: every run halts with work ≤ p(σ + bit length of the input), for every correct oracle; reason: the paper names no model; bit-cost RAM with an oracle port is the standard meaning of polynomial time with oracle access
--   - generalization: a demand oracle for the class C (any price function q ∈ C), plus the value oracle of p. 11 → the demand port answers only for the price function q = c of the instance (scaled by κ, restricted to subsets of A); value port for v; cost port for c_i; reason: less oracle power for the algorithm makes the claim stronger; the cost functions are part of the input (v, B, c), so a cost port is how a program reads them
--   - encoding: v : 2^U → ℝ₊, c_i ∈ ℝ₊^{2^{G_i}}, B, κ, Val real → rational values of bit length ≤ σ (σ is part of the input); B, κ, Val rational; reason: running time is measured in the encoding length of the numbers, which needs finite (rational) data
--   - correction: CDLP(A) value constraint Σ_{S ⊆ U₂} v(S) x_S ≤ Val → Σ_{S ⊆ A} v(S) x_S ≤ Val; reason: typo: every other sum of CDLP(A) ranges over S ⊆ A, and the theorem is stated for every A ⊆ U (with A = U₂, as in LP (1), both agree)
--   - encoding: "the following LPs can be solved" → the output x is feasible and attains the LP optimum (lpStar for BFLP; optimal among all feasible y for CDLP), written as a finite list of (mass, set) pairs; reason: an LP with 2^|A| variables is solved by a polynomially sparse optimal solution; the optimum exists (x = 0 is feasible and the feasible set is a polytope)
--   - encoding: v : 2^U → ℝ₊ and c_i ∈ C_i → v ≥ 0 and every c_i a monotone normalized player-i cost function; the claim holds for every class C; reason: the theorem holds for every instance, so for every class
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 2.1, p. 11, PDF 12

import Mathlib
import Definitions.hex_97.hex_52.Def_MultidimBFM_Oracles

namespace MultidimBFM

open Finset SantaClausNSW.MaxMin

/-- Theorem 2.1 (p. 11, PDF 12): with a demand oracle, BFLP(A) and CDLP(A) are solvable in
polynomial time. A deterministic oracle program solves each LP exactly — it outputs a sparse optimal
solution — within work polynomial in `σ` plus the input length, for every instance with
nonnegative values, monotone normalized player costs, rational data of bit length `≤ σ`, and every
correct oracle. (CDLP's printed `S ⊆ U₂` is read as `S ⊆ A`.) -/
theorem theorem_2_1 :
    (∃ P : Program, IsDeterministic P ∧ ∃ p : Polynomial ℕ,
      ∀ (n k : ℕ) (owner : Fin n → Fin k) (σ : ℕ) (v : Finset (Fin n) → ℝ) (c : Profile n k)
        (B : ℚ) (A : Finset (Fin n)) (O : Oracle),
        (∀ S, 0 ≤ v S) → (∀ i, IsCostFn owner i (c i)) → 0 ≤ B → IsRatInstance σ v c →
        IsInstanceOracle owner v c O →
        HaltsWithin P O (bflpInput owner σ B A) (p.eval (instSize σ (bflpInput owner σ B A))) ∧
        AllOutputs P O (bflpInput owner σ B A) (p.eval (instSize σ (bflpInput owner σ B A)))
          (fun l => IsBFLPFeasible owner (B : ℝ) c A (decSol n l) ∧
            ∑ S, v S * decSol n l S = lpStar owner v (B : ℝ) c A)) ∧
    (∃ P : Program, IsDeterministic P ∧ ∃ p : Polynomial ℕ,
      ∀ (n k : ℕ) (owner : Fin n → Fin k) (σ : ℕ) (v : Finset (Fin n) → ℝ) (c : Profile n k)
        (κ Val : ℚ) (A : Finset (Fin n)) (O : Oracle),
        (∀ S, 0 ≤ v S) → (∀ i, IsCostFn owner i (c i)) → 0 ≤ κ → 0 ≤ Val →
        IsRatInstance σ v c → IsInstanceOracle owner v c O →
        HaltsWithin P O (cdlpInput owner σ κ Val A)
          (p.eval (instSize σ (cdlpInput owner σ κ Val A))) ∧
        AllOutputs P O (cdlpInput owner σ κ Val A)
          (p.eval (instSize σ (cdlpInput owner σ κ Val A)))
          (fun l => IsCDLPOptimal owner v c A (κ : ℝ) (Val : ℝ) (decSol n l))) := by sorry

end MultidimBFM
