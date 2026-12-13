-- Prove2me | Theorems.hex_8d.hex_78.Thm_TransducerLCU_publicOffsetCayleyTemplate
-- name    : TransducerLCU.publicOffsetCayleyTemplate
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T09:30:28.913278+00:00
-- url     : https://prove2.me/theorems/8d78315b-b48d-52f0-bdb4-a34bb0f5fd3d
-- title:
--   Single-query Cayley transducer with a public offset
-- statement:
--   Let $F$ be a public Hermitian matrix of norm at most $b$ and $H_j$ the hidden Hermitian signal blocks of a shared-slot family with nonnegative weights $u_j$. Set $R=b+sum u_j>0$, $W=sum u_jC_j$, and assume $C_{max}ge1$. There is a public gate sandwich around one controlled call to the original shared select. On every promised hidden instance the sandwich transduces $operatorname{Cay}(Y)$ for $Y=(F+sum u_jH_j)/(4R)$. Its private resolvent is invertible with norm at most $6C_{max}$, and the squared catalyst norm is at most $1+W/(2R)$. The sandwich's layout exhibits the controlled call on the original select register, including any public spectator copies.
-- source:
--   https://arxiv.org/abs/2609.40073v1, Sections 3.2 and 4.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.publicOffsetCayleyTemplate
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b : ℝ)
    (hF : Fᴴ = F) (hb : ‖F‖ ≤ b) (hu : ∀ j, 0 ≤ u j) (hD : 1 ≤ D.Cmax)
    (hR : 0 < b + ∑ j, u j) :
    let R : ℝ := b + ∑ j, u j
    let W : ℝ := ∑ j, u j * D.C j
    let O := D.SelIdx × (Sig × Sys)
    ∃ (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
      (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
        let Y := ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0)
        let S := W₁ * callOp e false ctrl (D.selQ P) * W₀
        D.selQ P ∈ Matrix.unitaryGroup O ℂ ∧ Yᴴ = Y ∧
        ∃ Γ, IsTransducer S (cayley Y) Γ ∧ IsUnit (1 - tBlock S) ∧
          resolventNorm S ≤ 6 * D.Cmax ∧ wComplexity Γ ≤ 1 + W / (2 * R) := by sorry
