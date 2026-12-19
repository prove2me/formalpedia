-- Prove2me | Theorems.hex_d6.hex_a8.Thm_MultidimBFM_theorem_5_11_apx_mech
-- name    : MultidimBFM.theorem_5_11_apx_mech
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:23:47.701177+00:00
-- url     : https://prove2.me/theorems/d6a852b8-54e1-501f-8ea3-c14400746b7d
-- title:
--   Theorem 5.11 with an approximate $V_1$: the modified XOS-Gen is universally BF and $O(1)$-approximate
-- statement:
--   This is Theorem 5.11 (p. 31) in the form needed for polynomial time. The modified XOS-Gen of §5.3 is run with an **approximate** value $V_1$ in step 2, instead of the exact $V_1^*$.
--
--   **Setting.** There are $k\ge1$ players; player $i$ owns the items $G_i$. Each allowed cost function of player $i$ lies in a public class $C_i$ of normalized, monotone and superadditive costs. The valuation $v$ is a monotone XOS valuation and the budget is $B>0$. A random split $\omega$ partitions the players into $N_1$ and $N_2$, with item sets $U_1$ and $U_2$, and $V_1^*(\omega,c)=\max\{v(S):S\subseteq U_1,\ c(S)\le B\}$. Fix $\gamma\ge1$ and suppose the following rules are given.
--
--   1. **Approximate $V_1$.** A rule $\mathrm{knap}(\omega,c)$ with $V_1^*(\omega,c)/\gamma\le \mathrm{knap}(\omega,c)\le V_1^*(\omega,c)$. It depends only on the reports of the players in $N_1$.
--   2. **Step 3.** A rule $\mathrm{sel}(\omega,c)$ that, whenever $K=\mathrm{knap}(\omega,c)>0$, maximizes $v(S)-\tfrac{K}{2B}c(S)$ over $S\subseteq U_2$ with $v(S)\le K/2$.
--   3. **2ndOpt-CDemd.** A $\gamma$-approximation $\mathrm{apx}_i$ of $\mathrm{opt}_i$, together with the selection rules of the single-player mechanisms $M^{(1)}_i$ and $M^{(2)}_i$.
--
--   **Claim.** There exist a coin probability $p\in[0,1]$ and a constant $\alpha>0$, both depending only on $\gamma$, and payments, such that the resulting randomized mechanism has two properties:
--
--   1. It is universally budget-feasible: every outcome is truthful, individually rational, has no positive transfers, and pays at most $B$ in total.
--   2. For every profile $c$ in the class,
--
--   $$\alpha\cdot \mathrm{OPT}(c)\ \le\ \mathbb E[v(\text{allocation})],$$
--
--   where $\mathrm{OPT}$ is the benchmark of the paper.
--
--   **Formalization Note.** The proof takes $p=2/(3+16\gamma)$ and $\alpha=1/(64\gamma(3+16\gamma))$. Step 3 uses VCG payments at the price $\kappa=\mathrm{knap}/(2B)$. Truthfulness of step 3 uses that $\mathrm{knap}$ ignores the reports of $N_2$.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design (mission resource), §5.3, Theorem 5.11 (p. 31) and its proof: modified XOS-Gen with approximate V1 and 2ndOpt-CDemd

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

theorem theorem_5_11_apx_mech :
    ∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℝ), 0 < B →
      ∀ (knap : Split k → Profile n k → ℝ), IsKnapApprox owner C v B γ knap →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsXOSGenApxSel owner C v B (1 / 2) knap sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenApxAlloc owner v B knap sel apx m1sel m2sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenApxAlloc owner v B knap sel apx m1sel m2sel)
              pay).expValue v c := by sorry

end MultidimBFM
