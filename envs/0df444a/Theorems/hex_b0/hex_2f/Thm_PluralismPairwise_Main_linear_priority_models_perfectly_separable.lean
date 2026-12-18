-- Prove2me | Theorems.hex_b0.hex_2f.Thm_PluralismPairwise_Main_linear_priority_models_perfectly_separable
-- name    : PluralismPairwise.Main.linear_priority_models_perfectly_separable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:11.306359+00:00
-- url     : https://prove2.me/theorems/b02fbdd9-bef0-5d9b-a57a-85965d0ea26e
-- title:
--   Section 4.1.1 — linear priority models are perfectly separable
-- statement:
--   On every nonempty finite decision task, a linear priority model has constant projection gap $(\psi_j(x,y)-\psi_j(x,y'))/|X|$ for every feature, query, and background rule, and is therefore perfectly separable.
--
--   Differences from the source:
--   - generalization: the source feature map takes values in $[0,1]^d$ and weights lie in the unspecified set $\Omega$ → Lean's algebraic separability statement allows every real feature map and weight vector; reason: boundedness and simplex membership are unused and every source instance specializes to Lean
--   - encoding: the source implicitly divides by a positive $|X|$ → Lean binds a nonempty input type; reason: this excludes only the undefined empty-task average
-- source:
--   arXiv:2607.02672v2, Section 4.1.1, p. 22 (PDF 23)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Section 4.1.1, p. 22 (PDF 23). -/
theorem linear_priority_models_perfectly_separable {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] {Y : X → Type*} [∀ x, Fintype (Y x)] {d : ℕ}
    (psi : (x : X) → Y x → Fin d → ℝ) (w : Fin d → ℝ) :
    PerfectlySeparableModel (linearPriorityModel psi w) ∧
    ∀ (q : Query X Y) (j : Fin d) (F : Rule X Y),
      gap (linearPriorityModel psi w) j F q =
        (1 / (Fintype.card X : ℝ)) * (psi q.x q.y j - psi q.x q.y' j) := by sorry

end PluralismPairwise.Main
