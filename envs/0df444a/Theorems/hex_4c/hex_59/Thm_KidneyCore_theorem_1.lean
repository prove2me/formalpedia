-- Prove2me | Theorems.hex_4c.hex_59.Thm_KidneyCore_theorem_1
-- name    : KidneyCore.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:49.748752+00:00
-- url     : https://prove2.me/theorems/4c5942e5-303d-5fe9-a176-b28bccbd1686
-- title:
--   Theorem 1 — linear worst-case supplementation lower bound
-- statement:
--   For every cycle bound $\Delta\ge2$, there is a positive constant $C_\Delta$ and, beyond every requested size threshold, a well-formed three-organization partition exchange economy whose supplemented core remains empty with a donor budget $\lfloor C_\Delta|V|\rfloor$.
--
--   Differences from the source:
--   - encoding: the real quantity $C_\Delta|V|$ as a donor count → $\lfloor C_\Delta|V|\rfloor$ donors; reason: donor budgets are natural numbers and this is the canonical integer reading of the printed linear bound.
-- source:
--   arXiv:2602.10725v2, Theorem 1

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

namespace KidneyCore

/-- Theorem 1, arXiv:2602.10725v2, p. 11: at every fixed cycle bound, a positive linear donor
budget can fail for arbitrarily large three-organization economies. -/
theorem theorem_1 :
    ∀ Δ : ℕ, 2 ≤ Δ → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
        ∃ E : Economy (Fin 3) (Fin m), E.WellFormed ∧ E.graph.cycleBound = Δ ∧
          ¬ HasSupplementedCoreAtMost E (linearDonorBudget C m) := by sorry

end KidneyCore
