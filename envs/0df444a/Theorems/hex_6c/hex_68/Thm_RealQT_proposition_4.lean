-- Prove2me | Theorems.hex_6c.hex_68.Thm_RealQT_proposition_4
-- name    : RealQT.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:17.575414+00:00
-- url     : https://prove2.me/theorems/6c68004d-c7fc-5d97-bfe4-9af5ab4fbc61
-- title:
--   Proposition 4 — single-partite QT models embed in RQT models of twice the size
-- statement:
--   For every finite-dimensional complex space $\mathbb C^d$ there are injective real-linear maps $M,E:\mathbb C^{d\times d}\to\mathbb R^{2d\times2d}$ such that
--
--   1. $M(\rho)$ is an RQT state for every QT state $\rho$;
--   2. $E(A)$ is an RQT effect for every QT effect $A$, and $\{E(A_a)\}_a$ is an RQT POVM for every QT POVM $\{A_a\}_a$;
--   3. $\operatorname{Re}\operatorname{tr}[\rho A]=\operatorname{tr}[M(\rho)E(A)]$ for every QT state $\rho$ and every Hermitian $A$ (for which $\operatorname{tr}[\rho A]$ is real).
--
--   Every single-party QT prediction is thus reproduced by RQT with twice the dimension.
--
--   Differences from the source:
--   - generalization: $\operatorname{tr}[\rho A_{a|x}]=\operatorname{tr}[M(\rho)E(A_{a|x})]$ for POVM elements → the identity for every Hermitian $A$, with $\operatorname{Re}$ on the left; reason: POVM elements are Hermitian, where $\operatorname{tr}[\rho A]$ is real
--   - encoding: $\mathbb C^{d_A\times d_A}\to\mathbb R^{2d_A\times2d_A}$ → matrices indexed by any finite type $\iota$ and by $\{0,1\}\times\iota$; reason: the empty index set is a trivial case
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 13 (PDF p. 13), Proposition 4, eq. (13)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 4** (single-partite QT models are sub-models of single-partite RQT models, eq. (13),
p. 13). For every finite-dimensional complex space `ℂ^d` there are injective real-linear maps
`M, E : ℂ^{d×d} → ℝ^{2d×2d}` such that `M` sends every QT state to an RQT state, `E` sends every QT
effect to an RQT effect and every QT POVM to an RQT POVM, and `Re tr[ρ A] = tr[M(ρ) E(A)]` for every
state `ρ` and every Hermitian `A` (for which `tr[ρ A]` is real). -/
theorem proposition_4 (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ M E : Matrix ι ι ℂ →ₗ[ℝ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ,
      Function.Injective M ∧ Function.Injective E ∧
      (∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ A : Matrix ι ι ℂ, IsEffect A → IsEffect (E A)) ∧
      (∀ (α : Type) [Fintype α] (F : α → Matrix ι ι ℂ), IsPOVM F → IsPOVM (fun a => E (F a))) ∧
      ∀ ρ A : Matrix ι ι ℂ, IsDensity ρ → A.IsHermitian → (ρ * A).trace.re = (M ρ * E A).trace := by sorry

end RealQT
