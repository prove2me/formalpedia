-- Prove2me | Theorems.hex_9c.hex_e5.Thm_WernerTwoCopy_ppt_undistillable
-- name    : WernerTwoCopy.ppt_undistillable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:41.092599+00:00
-- url     : https://prove2.me/theorems/9ce5c903-73ca-5d1c-9bf9-e54a09bce3f5
-- title:
--   Section 1.2 — a PPT matrix gives $(\varrho^{T_B})^{\otimes n}\succeq0$ and is undistillable at every number of copies
-- statement:
--   Let $\varrho$ be a complex matrix on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ whose partial transpose is positive semidefinite, $\varrho^{T_B}\succeq0$. Then for every number of copies $n$:
--
--   1. $(\varrho^{T_B})^{\otimes n}\succeq0$;
--   2. $\langle\psi|(\varrho^{T_B})^{\otimes n}|\psi\rangle\ge0$ for every vector $\psi$;
--   3. $\varrho$ is not $n$-copy distillable;
--
--   in particular $\varrho$ is two-copy undistillable. Non-positivity of the partial transpose is therefore necessary for distillability.
--
--   Differences from the source:
--   - generalization: a state $\varrho$ → any complex matrix $\varrho$ on $A\times B$ with $\varrho^{T_B}\succeq0$, over arbitrary finite index types; reason: the argument uses only $\varrho^{T_B}\succeq0$; every state with positive partial transpose is a special case
--   - reading: "$\varrho$ is undistillable at every number of copies" → for every $n$, $\varrho$ is not $n$-copy distillable (the Section 1.2 definition with $n$ copies), plus two-copy undistillability; reason: the paper defines only two-copy distillability; its $n$-copy analogue is the definition with $(\varrho^{T_B})^{\otimes n}$ and Schmidt rank across $A_1\cdots A_n:B_1\cdots B_n$
--   - encoding: $\langle\psi|(\varrho^{T_B})^{\otimes n}|\psi\rangle\ge0$, $n\ge1$ → $0\le\langle\psi|\cdot|\psi\rangle$ in the complex order (real and nonnegative), for every $n\in\mathbb N$; reason: the complex order states that the value is real and nonnegative; $n=0$ is the trivial $1\times1$ matrix $1$
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 1.2, second paragraph, p. 1

import Mathlib
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **PPT undistillability** (Section 1.2), arXiv:2607.24309v1, p. 1. If `ϱ^{T_B} ⪰ 0`, then
`(ϱ^{T_B})^{⊗n} ⪰ 0` for every `n`, so `⟨ψ|(ϱ^{T_B})^{⊗n}|ψ⟩ ≥ 0` for every `ψ`, and `ϱ` is
undistillable at every number of copies; in particular it is two-copy undistillable. -/
theorem ppt_undistillable {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hppt : (partialTransposeB ρ).PosSemidef) :
    (∀ n : ℕ, (kronPow (partialTransposeB ρ) n).PosSemidef) ∧
    (∀ (n : ℕ) (ψ : (Fin n → A × B) → ℂ), 0 ≤ star ψ ⬝ᵥ (kronPow (partialTransposeB ρ) n *ᵥ ψ)) ∧
    (∀ n : ℕ, ¬ NCopyDistillable ρ n) ∧
    ¬ TwoCopyDistillable ρ := by sorry

end WernerTwoCopy
