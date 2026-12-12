-- Prove2me | Theorems.hex_ba.hex_1a.Thm_MindUploadingTheory_MUT_task_constrained_cyclic_heat
-- name    : MindUploadingTheory.MUT_task_constrained_cyclic_heat
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:33:42.360132+00:00
-- url     : https://prove2.me/theorems/ba1adb9d-3d22-5912-afe1-e8d3e94778bf
-- title:
--   Task-constrained minimum erased information bounds every admissible ledger
-- statement:
--   For every feasible finite deterministic reconstruction problem, a retained-output map minimizing actual erased information exists. Its cost is nonnegative. Multiplying that minimum by c gives a lower bound for the total heat of every complete-memory ledger meeting the task accuracy and the explicit stage thermodynamic premises. For the equal-energy single-bath model c=k_B Θ ln 2. No attainability claim about physical heat or universal charge per gate is made.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized conditional specification dated 2026-12-02; the restrictions and additional assumptions are stated explicitly. Source problem B22.

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
open scoped BigOperators

namespace MindUploadingTheory
theorem MUT_task_constrained_cyclic_heat {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (loss : X → Y → ℝ) (hloss : ∀ x y, 0 ≤ loss x y)
    (ε c : ℝ) (hc : 0 < c)
    (hfeasible : ∃ f : X → Y, MUT_taskLoss p loss f ≤ ε) :
    ∃ fstar : X → Y,
      MUT_taskLoss p loss fstar ≤ ε ∧
      0 ≤ MUT_erasedBits p fstar ∧
      (∀ f : X → Y, MUT_taskLoss p loss f ≤ ε →
        MUT_erasedBits p fstar ≤ MUT_erasedBits p f) ∧
      (∀ (M : Type) [Fintype M] [DecidableEq M]
        (f : X → Y) (L : ℕ) (state : ℕ → X → M) (heat : ℕ → ℝ),
        MUT_taskLoss p loss f ≤ ε →
        MUT_thermalLedger p f c L state heat →
        c * MUT_erasedBits p fstar ≤ c * MUT_erasedBits p f ∧
        c * MUT_erasedBits p f ≤ ∑ t ∈ Finset.range L, heat t) := by sorry
end MindUploadingTheory
