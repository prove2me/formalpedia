-- Prove2me | Theorems.hex_9a.hex_c9.Thm_KeychainProblem_protocol2_optimal
-- name    : KeychainProblem.protocol2_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:39:34.040989+00:00
-- url     : https://prove2.me/theorems/9ac9f763-7818-5e0e-b5d0-82b8c324a6e1
-- title:
--   Protocol 2 attains the unrestricted Bayes optimum
-- statement:
--   Let a finite collection of scenarios have nonnegative weights $p_i$, correct keys $k_i$, and finite sequences of chains $C_i$. There exists an information-set map $\sigma$ whose execution under Protocol 2 is valid, deterministic, and exploitative, and whose total weighted reward satisfies
--   $$
--   \sum_i p_i r_i(\pi)\leq \sum_i p_i r_i(\operatorname{Protocol2}(\sigma))
--   $$
--   for every valid randomized history-dependent policy $\pi$.
--
--   This gives the policy representation used just before the laminar matching reduction and includes the known-order setting when the chain sequences agree.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Step 1, pp. 10–11 (Protocol 2); Observation 1, p. 7.

import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
open KeychainProblem

theorem KeychainProblem.protocol2_optimal {n : ℕ} {ι : Type} [Fintype ι]
    (k : ι → Fin n) (cs : ι → List (Finset (Fin n))) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ σ : List (Finset (Fin n)) → Option (Fin n),
      (protocol2 σ).Valid ∧ (protocol2 σ).Deterministic ∧ (protocol2 σ).Exploitative ∧
      ∀ π : KPolicy n, π.Valid →
        ∑ i, p i * runReward π {k i} (cs i) [] ≤
        ∑ i, p i * runReward (protocol2 σ) {k i} (cs i) [] := by sorry
