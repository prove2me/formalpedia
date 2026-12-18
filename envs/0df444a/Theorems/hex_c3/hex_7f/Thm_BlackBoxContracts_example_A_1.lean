-- Prove2me | Theorems.hex_c3.hex_7f.Thm_BlackBoxContracts_example_A_1
-- name    : BlackBoxContracts.example_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:30.413798+00:00
-- url     : https://prove2.me/theorems/c37fb4cb-1252-56cf-81d9-f28dac2e3911
-- title:
--   Example A.1 (Separation Example) — f = 180/180/200 is monotone, submodular and gross substitutes; best PNE 180, an MNE gives 183.6
-- statement:
--   For two agents with one action each, costs $1,1$ and $f(\emptyset)=0$, $f(\{1\})=f(\{2\})=180$, $f(\{1,2\})=200$: (a) $f$ is monotone, submodular and gross substitutes; (b) every PNE under every contract gives the principal at most $180$, and some PNE under some contract gives exactly $180$; (c) under the contract $(1/36,1/36)$ the product distribution in which each agent acts independently with probability $0.9$ is an MNE with principal utility $183.6=918/5$.
--
--   Differences from the source:
--   - reading: the example's sentence describes the instance only → the claims the paper makes and proves about it (pp. 26–27): monotone, submodular, gross substitutes; best PNE utility 180; an MNE with utility 183.6; reason: the example exists to establish these claims (Appendix A, Table 1 lower bound)
--   - encoding: agents 1, 2 → Fin 2 (index k − 1), owner = id; reason: relabeling
-- source:
--   arXiv:2511.19358v1, Example A.1 (Separation Example), p. 26

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Example A.1 (Separation Example)** (arXiv:2511.19358v1, pp. 26–27). Two identical agents
`A = {1, 2}` with costs `c(1) = c(2) = 1` and the submodular reward `f(∅) = 0`, `f(1) = f(2) = 180`,
`f({1, 2}) = 200`.

The claims made about the example on pp. 26–27: (a) `f` is monotone, submodular and gross-substitutes;
(b) the highest principal utility in a pure Nash equilibrium is `180` (every PNE under every contract
gives at most `180`, and some PNE under some contract gives exactly `180`); (c) under the contract
`α = (1/36, 1/36)` the product distribution in which each agent acts independently with probability
`0.9` is a mixed Nash equilibrium with principal utility `183.6 = 918/5`. -/
theorem example_A_1 :
    (IsMonotone separationReward ∧ IsSubmodular separationReward ∧
      IsGrossSubstitutes separationReward) ∧
    ((∀ (α : Fin 2 → ℝ) (S : Finset (Fin 2)), IsContract α → separationModel.IsPNE α S →
        separationModel.principalUtil α S ≤ 180) ∧
      ∃ (α : Fin 2 → ℝ) (S : Finset (Fin 2)), IsContract α ∧ separationModel.IsPNE α S ∧
        separationModel.principalUtil α S = 180) ∧
    (IsContract (fun _ : Fin 2 => (1 / 36 : ℝ)) ∧
      ∃ D : PMF (Finset (Fin 2)),
        (∀ S, D S = if S.card = 2 then 81 / 100 else if S.card = 1 then 9 / 100 else 1 / 100) ∧
        separationModel.IsMNE (fun _ => 1 / 36) D ∧
        separationModel.principalUtilD (fun _ => 1 / 36) D = 918 / 5) := by sorry

end BlackBoxContracts
