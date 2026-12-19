-- Prove2me | Theorems.hex_70.hex_15.Thm_MultidimBFM_theorem_5_11_v3_mech
-- name    : MultidimBFM.theorem_5_11_v3_mech
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:16.610216+00:00
-- url     : https://prove2.me/theorems/7015e635-a730-5369-9696-f74968e5106f
-- title:
--   Theorem 5.11 (mechanism part): modified XOS-Gen with 2ndOpt-CDemd is universally budget feasible and $O(\gamma)$-approximate
-- statement:
--   This is the mechanism-design part of Theorem 5.11 (the modified Algorithm XOS-Gen, in which Mechanism 2ndOpt is replaced by Mechanism 2ndOpt-CDemd), with step 2 computing $V_1 = V^*_1$ exactly as printed.
--
--   Let $U$ be a finite set of items partitioned among players $N=[k]$ into the sets $G_1,\dots,G_k$. Let $v : 2^U \to \mathbb R_+$ be a normalized, monotone XOS valuation, let every player's public class $\mathcal C_i$ consist of monotone, normalized, superadditive cost functions, and let $B>0$ be the budget. For each player $i$ let $\mathrm{opt}_i = \max\{v(S) : S \subseteq G_i,\ c_i(S)\le B\}$.
--
--   **Claim.** For every $\gamma \ge 1$ there are $p\in[0,1]$ and $\alpha>0$, depending only on $\gamma$, such that the following holds on every instance as above. Run the modified XOS-Gen with $\lambda = 1/2$: with probability $p$ (after a uniformly random split $N = N_1\cup N_2$) it outputs a constrained demand answer
--   $$S^* \in \operatorname{argmax}\Big\{ v(S) - \tfrac{V_1}{2B}\, c(S) : S\subseteq U_2,\ v(S)\le \tfrac{V_1}{2}\Big\},\qquad V_1 = \max\{v(S): S\subseteq U_1,\ c(S)\le B\},$$
--   and with probability $1-p$ it runs 2ndOpt-CDemd on an independent split and an independent fair bit $j$ (the single-player mechanisms $M^{(1)}_i$, $M^{(2)}_i$ with target $\mathrm{Val} = \max_{i\in N_1}\mathrm{opt}'_i$, the smallest successful $i\in N_2$ winning). For every $\gamma$-approximation rule $\mathrm{opt}_i/\gamma \le \mathrm{opt}'_i \le \mathrm{opt}_i$ and every choice of the argmax/argmin selection rules, there are payments making this mixture universally budget feasible (every outcome is a truthful, individually rational, budget-feasible deterministic mechanism without positive transfers) with
--   $$\mathbb E\big[v(\text{output})\big] \;\ge\; \alpha\cdot \mathrm{OPT}_{\mathrm{Bench}}(v,B,c)\qquad\text{for every } c\in\mathcal C.$$
--
--   This is the first conjunct of `MultidimBFM.theorem_5_11_v3`; together with the polynomial-time clause `MultidimBFM.theorem_5_11_v3_poly` it gives that theorem.
--
--   **Formalization Note.** Items are `Fin n`, players `Fin k` with `0 < k`, the partition is an owner map; step 3 outputs $\emptyset$ when $V_1 = 0$ (boundary repair, as in `MultidimBFM.xosGenCDemdAlloc`).
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11, p. 31, PDF 32 (first conjunct of MultidimBFM.theorem_5_11_v3)

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

theorem theorem_5_11_v3_mech :
    ∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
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
              pay).expValue v c := by sorry

end MultidimBFM
