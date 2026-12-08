-- Prove2me | Theorems.hex_4a.hex_74.Thm_ProductStateApprox_lemma_18_6
-- name    : ProductStateApprox.lemma_18_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:12.79285+00:00
-- url     : https://prove2.me/theorems/4a74814b-290e-56cc-850e-f3401c3a359b
-- title:
--   Lemma 18, part 6 (Upper Limit) — $I(Q_1:Q_2)\le2\min\ln|Q_i|$, $I(X_1:X_2)\le\min\ln|Q_i|$
-- statement:
--   For every state $\rho$ on $Q_1\otimes Q_2$ and measurements $\Lambda_1,\Lambda_2$ (finite POVMs),
--   $$I(Q_1:Q_2)_\rho\le2\min(\ln|Q_1|,\ln|Q_2|)\quad(30),\qquad I(X_1:X_2)_{(\Lambda_1\otimes\Lambda_2)(\rho)}\le\min(\ln|Q_1|,\ln|Q_2|)\quad(31),$$
--   $|Q|$ the dimension. Both are part of the statement.
--
--   Differences from the source: none.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 6 (Upper Limit), p. 19

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 6 (Upper Limit), Eqs. (30)–(31), p. 19: for every state `ρ` on `Q_1 ⊗ Q_2` and
measurements `Λ_1, Λ_2` (finite POVMs),
`I(Q_1 : Q_2)_ρ ≤ 2 min(ln |Q_1|, ln |Q_2|)` and
`I(X_1 : X_2)_{(Λ_1 ⊗ Λ_2)(ρ)} ≤ min(ln |Q_1|, ln |Q_2|)`, `|Q|` the dimension. -/
theorem lemma_18_6 {α β X₁ X₂ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsState ρ)
    (M₁ : X₁ → Matrix α α ℂ) (M₂ : X₂ → Matrix β β ℂ) (h₁ : IsPOVM M₁) (h₂ : IsPOVM M₂) :
    qMI ρ ≤ 2 * min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) ∧
      qMI (measBoth M₁ M₂ ρ) ≤ min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) := by sorry

end ProductStateApprox
