-- Prove2me | Theorems.hex_a5.hex_9a.Thm_MultidimBFM_theorem_5_11_v3_poly
-- name    : MultidimBFM.theorem_5_11_v3_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:33.604276+00:00
-- url     : https://prove2.me/theorems/a59a7030-7a5a-5c89-9ace-82df6a197d70
-- title:
--   Theorem 5.11 (polytime part): the modified XOS-Gen with approximate step 2 runs in polynomial time with a constrained demand oracle
-- statement:
--   This is the polynomial-running-time part of Theorem 5.11 (the modified Algorithm XOS-Gen with 2ndOpt-CDemd), in the corrected form in which step 2's exact $V^*_1$ is replaced by an approximation computed from the reports of $N_1$ (as in Algorithm Additive and Mechanism $M2$).
--
--   Let $U$ be a finite nonempty set of items partitioned among players $[k]$, let $v$ be a normalized monotone XOS valuation, let every public cost class consist of monotone, normalized, superadditive cost functions, and let $B>0$ be a rational budget. Access to the instance is through a local family of correct constrained-demand oracles (demand, constrained demand $\operatorname{argmax}\{v(S)-\kappa c(S): S\subseteq A,\ v(S)\le \mathrm{Val}\}$, value and cost ports), one oracle per reported profile.
--
--   **Claim.** For every $\gamma>2$ there are $p\in[0,1]$, $\alpha>0$, one oracle program $P$ of the randomized oracle RAM and one polynomial $p'$ such that on every such instance there are
--   1. a $\gamma$-approximation $V_1$ of $V^*_1 = \max\{v(S) : S\subseteq U_1,\ c(S)\le B\}$ reading only the reports of $N_1$,
--   2. a step-3 rule $S^*\in\operatorname{argmax}\{v(S) - \tfrac{V_1}{2B}c(S) : S\subseteq U_2,\ v(S)\le V_1/2\}$,
--   3. a $\gamma$-approximation rule for the $\mathrm{opt}_i$, rules for $M^{(1)}$, $M^{(2)}$, and payments,
--
--   such that the resulting mixture is universally budget feasible with expected value at least $\alpha\cdot\mathrm{OPT}_{\mathrm{Bench}}(v,B,c)$, and $P$ runs it: on every report with rational data of bit length at most $\sigma$, every run of $P$ halts within $p'(\sigma + |\text{input}|)$ work and its output list ($\mathbf 1_S$ followed by the $k$ payments) has exactly the law of the mixture's outcome.
--
--   This is the second conjunct of `MultidimBFM.theorem_5_11_v3`; together with `MultidimBFM.theorem_5_11_v3_mech` it gives that theorem.
--
--   **Formalization Note.** The machine is `SantaClausNSW.MaxMin.Program` (exact rationals, bit-cost work, fair coins and exact sampling, one oracle port); the approximation factor $\gamma$ of both approximate subroutines is the paper's $2+\varepsilon$ (§8.1).
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11, p. 31, PDF 32 (second conjunct of MultidimBFM.theorem_5_11_v3), with §8.1 for the approximation of $V^*_1$ and $\mathrm{opt}_i$

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

theorem theorem_5_11_v3_poly :
    ∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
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
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c := by sorry

end MultidimBFM
