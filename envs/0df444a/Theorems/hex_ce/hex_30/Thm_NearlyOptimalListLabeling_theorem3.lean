-- Prove2me | Theorems.hex_ce.hex_30.Thm_NearlyOptimalListLabeling_theorem3
-- name    : NearlyOptimalListLabeling.theorem3
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:01:23.709422+00:00
-- url     : https://prove2.me/theorems/ce302169-0fc1-59c6-8b88-487294b33e42
-- title:
--   Theorem 3 — See-Saw in the preloaded insertion regime
-- statement:
--   For sufficiently large $m$, put $n=\lfloor m/2\rfloor$. Starting with $\lfloor m/4\rfloor$ keys, See-Saw maintains valid placements while processing up to $\lfloor m/4\rfloor$ insertions. Every fixed prefix of length $\ell$ has expected total work at most
--   $$
--   O\!\left(\ell(\log n)(\log\log n)^3\right).
--   $$
--
--   The statement names the actual execution, including its independently sampled branch scales and the classical leaf interface.
--
--   **Formalization note.** The preloaded count and insertion limit are $\lfloor m/4\rfloor$, and $n=\lfloor m/2\rfloor$. The draft chooses a valid and efficient leaf procedure and fixed positive tuning constants, then requires $K>0$, $\beta\ge600$, $\beta\ge1000K$, and $\alpha\ge100\beta$ at each sufficiently large size. These make the paper's large-parameter convention explicit. The expected bound controls all four recorded charges, which dominate actual relabelings by the placement-correctness clause. The model uses the complementary child intervals and the lifetime reset counter of §4.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §§3 and 5, p. 3. https://arxiv.org/pdf/2405.00807v1#page=4

import Definitions.hex_c2.hex_01.Def_NearlyOptimalListLabeling_Execution

namespace NearlyOptimalListLabeling

theorem theorem3 :
    ∃ leaf : LeafRule, leaf.valid ∧ leaf.efficient ∧
    ∃ a b C : ℝ, 0 < b ∧ 100 * b ≤ a ∧ 0 < C ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let p : Tuning := ⟨m / 2, a, b⟩
      p.admissible ∧ ∀ initial inserts : List ℕ, Execution.AdmissibleInput m initial inserts →
        (∀ run ∈ (Execution.law p leaf m initial inserts).support, run.Correct m initial inserts) ∧
        Execution.averageWork p leaf m initial inserts ChargeBreakdown.total ≤
          ENNReal.ofReal (C * inserts.length * seeSawRate (m / 2)) := by sorry

end NearlyOptimalListLabeling
