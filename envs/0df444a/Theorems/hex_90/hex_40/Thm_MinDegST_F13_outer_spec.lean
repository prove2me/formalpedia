-- Prove2me | Theorems.hex_90.hex_40.Thm_MinDegST_F13_outer_spec
-- name    : MinDegST.F13.outer_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T18:08:14.709666+00:00
-- url     : https://prove2.me/theorems/904047e0-3414-538d-ba1d-abbd3b27c3ac
-- title:
--   Specification of the loop over the forest components
-- statement:
--   Given the global memory built from the graph and the forest, `outer` terminates within $\sum_{v<n}wt(v)+10n+10$ steps, changes only its working cells, and reaches a state in which every vertex has been assigned to a processed component, with each component's region procedure completed and recorded.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 13.2

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem outer_spec {V n k H0 W : ℕ} {es fs : List (ℕ × ℕ)} {Cmp : ℕ → Finset ℕ} {root pr dep : ℕ → ℕ}
    {path : ℕ → ℕ → Finset ℕ}
    (D : Data n k es fs Cmp root pr dep path) (Z : Sizes V n H0 W es fs)
    {σ : Regs} (G : Glob n k H0 W es fs σ) (hn : n ≤ V)
    (hz : ∀ v < n, σ (H0 + 3 * n + v) = 0 ∧ σ (H0 + 6 * n + v) = 0)
    (hz' : ∀ a, W ≤ a → a < W + 3 * n → σ a = 0) :
    Runs V outer σ (fun t σ' => t ≤ (∑ v ∈ Finset.range n, wt n es fs v) + 10 * n + 10 ∧
      Keep n H0 W σ σ' ∧ ∃ j st QC, Inv V n k H0 W es fs Cmp pr path σ' j st QC ∧
        ∀ v < n, st v ≠ 0) := by sorry

end MinDegST.F13
