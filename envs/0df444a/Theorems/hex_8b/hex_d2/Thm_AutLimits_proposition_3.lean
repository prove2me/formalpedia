-- Prove2me | Theorems.hex_8b.hex_d2.Thm_AutLimits_proposition_3
-- name    : AutLimits.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:16:44.243296+00:00
-- url     : https://prove2.me/theorems/8bd2eccf-208a-5f14-b533-d33e836280f4
-- title:
--   Proposition 3 (p. 34) — Useful characteristic polynomial identities
-- statement:
--   **Proposition 3** (arXiv:2609.19250v1, p. 34). Over F2: (1) for a T-invariant flag 0 = V0 ⊆ … ⊆ Vr = V, χ_T = ∏ χ_{T,Vi/Vi−1}; (2) for π ∈ S_m with cycle lengths ℓ1..ℓs, χ_{Pπ}(x) = ∏(x^{ℓj} − 1), and irreducible f, f′ of the same odd order satisfy ν_f(x^r − 1) = ν_{f′}(x^r − 1) for all r ≥ 1, hence ν_f(χ_{Pπ}) = ν_{f′}(χ_{Pπ}); (3) for A ∈ GL(m,F2), χ_{A⁻¹} = χ_{A⁻ᵀ} = χ*_A and ν_f(χ_{A⁻ᵀ}) = ν_{f*}(χ_A) for irreducible f with f(0) ≠ 0; for T preserving a nondegenerate symmetric bilinear form β and T-invariant W, W^{⊥β} is T-invariant, the pairing V/W × W^{⊥β} → F2 is nondegenerate with contragredient induced actions, and χ_{T,V/W} = χ*_{T,W^{⊥β}}; (4) for M ∈ Sp(2k,F2), χ_M = χ*_M and ν_f(χ_M) = ν_{f*}(χ_M).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: the induced actions on V_i/V_{i-1}, V/W and W^{⊥β} → any linear maps Tq, TQ, TW with Tq[v] = [Tv], TQ[v] = [Tv], TW u = T u (these exist and are unique); reason: avoids constructing the quotient maps inside the statement
--   - encoding: cycle lengths ℓ_1, …, ℓ_s of π (including fixed points) → π.partition.parts (cycle type with fixed points as 1-cycles); P_π = Mathlib permMatrix; reason: characteristic polynomials are conjugation-invariant, so the matrix convention for P_π does not matter
--   - reading: the induced actions on V/W and W^{⊥β} are contragredient (represented by A and A^{-⊤} in dual bases) → the pairing V/W × W^{⊥β} → F₂ is nondegenerate (both kernels trivial) and χ_{T,V/W} = χ*_{T,W^{⊥β}}; reason: contragredience is the invariance β(Tv, Tu) = β(v, u) (a hypothesis) on a nondegenerate pairing; its stated consequence (A54) is kept
--   - encoding: f(0) ≠ 0, same odd order → f.coeff 0 ≠ 0; polyOrder f = polyOrder f′ odd (polyOrder = least r ≥ 1 with f ∣ x^r − 1); reason: Definitions 27-32
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 3, p. 34

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials

set_option autoImplicit false

open Matrix Pointwise Polynomial

namespace AutLimits

/-- **Proposition 3** (characteristic polynomial identities over `F₂`; arXiv:2609.19250v1,
pp. 34-35, Eqs. (A50)-(A55)).
1. For a linear operator `T` on a finite-dimensional `F₂`-space `V` and a `T`-invariant flag
   `0 = V₀ ⊆ V₁ ⊆ ⋯ ⊆ V_r = V`, `χ_T = ∏ᵢ χ_{T, Vᵢ/Vᵢ₋₁}` (the induced actions `Tq i` on the
   quotients are any maps with `Tq i [v] = [T v]`).
2. For `π ∈ S_m` with cycle lengths `ℓ₁, …, ℓ_s` (fixed points included), `χ_{P_π} = ∏ (x^{ℓⱼ} - 1)`;
   irreducible `f, f'` of the same odd order have `ν_f(x^r - 1) = ν_{f'}(x^r - 1)` for every
   `r ≥ 1`, hence `ν_f(χ_{P_π}) = ν_{f'}(χ_{P_π})`.
3. For `A ∈ GL(m, F₂)`, `χ_{A⁻¹} = χ_{A⁻ᵀ} = χ_A*`, hence `ν_f(χ_{A⁻ᵀ}) = ν_{f*}(χ_A)` for
   irreducible `f` with `f(0) ≠ 0`. For `T` preserving a nondegenerate symmetric bilinear form
   `β` and a `T`-invariant `W`, `W^{⊥β}` is `T`-invariant, the pairing `V/W × W^{⊥β} → F₂` is
   nondegenerate, and `χ_{T,V/W} = χ*_{T,W^{⊥β}}` (the induced actions are any maps with
   `TQ [v] = [T v]`, `TW u = T u`).
4. For `M ∈ Sp(2k, F₂)`, `χ_M = χ_M*`, hence `ν_f(χ_M) = ν_{f*}(χ_M)` for irreducible `f` with
   `f(0) ≠ 0`.

Differences from the source: see the item's `natural_language_statement`. -/
theorem proposition_3 :
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (r : ℕ) (F : Fin (r + 1) → Submodule (ZMod 2) V)
      (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤) (hmono : Monotone F)
      (hinv : ∀ i, ∀ v ∈ F i, T v ∈ F i)
      (Tq : ∀ i : Fin r, (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) →ₗ[ZMod 2]
        (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype))
      (hTq : ∀ (i : Fin r) (v : F i.succ),
        Tq i (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨T v, hinv i.succ v v.2⟩),
      T.charpoly = ∏ i, (Tq i).charpoly) ∧
    (∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
      (π.permMatrix (ZMod 2)).charpoly = (π.partition.parts.map fun ℓ => X ^ ℓ - 1).prod) ∧
    (∀ f f' : (ZMod 2)[X], Irreducible f → Irreducible f' → polyOrder f = polyOrder f' →
      Odd (polyOrder f) →
      (∀ r : ℕ, 1 ≤ r → nu f (X ^ r - 1) = nu f' (X ^ r - 1)) ∧
      ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
        nu f (π.permMatrix (ZMod 2)).charpoly = nu f' (π.permMatrix (ZMod 2)).charpoly) ∧
    (∀ (m : ℕ) (A : GLk m),
      ((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly =
          (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly ∧
        (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
          recip (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly ∧
        ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
          nu f (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
            nu (recip f) (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly) ∧
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (β : LinearMap.BilinForm (ZMod 2) V), β.IsSymm → β.Nondegenerate →
      (∀ v w, β (T v) (T w) = β v w) → ∀ W : Submodule (ZMod 2) V, (∀ w ∈ W, T w ∈ W) →
      (∀ u ∈ β.orthogonal W, T u ∈ β.orthogonal W) ∧
      (∀ v : V, (∀ u ∈ β.orthogonal W, β v u = 0) → v ∈ W) ∧
      (∀ u ∈ β.orthogonal W, (∀ v : V, β v u = 0) → u = 0) ∧
      ∀ (TQ : (V ⧸ W) →ₗ[ZMod 2] (V ⧸ W)) (TW : β.orthogonal W →ₗ[ZMod 2] β.orthogonal W),
        (∀ v, TQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v)) →
        (∀ u, (TW u : V) = T u) →
        TQ.charpoly = recip TW.charpoly) ∧
    (∀ (k : ℕ) (M : Sp (Fin k)),
      (toBMat M).charpoly = recip (toBMat M).charpoly ∧
      ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
        nu f (toBMat M).charpoly = nu (recip f) (toBMat M).charpoly) := by sorry

end AutLimits
