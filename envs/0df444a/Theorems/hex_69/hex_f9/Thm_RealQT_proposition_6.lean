-- Prove2me | Theorems.hex_69.hex_f9.Thm_RealQT_proposition_6
-- name    : RealQT.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:41.694502+00:00
-- url     : https://prove2.me/theorems/69f95769-b949-5949-b847-7df35eb4eb10
-- title:
--   Proposition 6 — single-source local QT models embed in local RQT models
-- statement:
--   Let $n\ge1$ parties have complex spaces $\mathbb C^{d_i}$. There are an injective real-linear map $M$ from operators on $\bigotimes_i\mathbb C^{d_i}$ to operators on $\bigotimes_i\mathbb R^{2d_i}$ and injective real-linear local maps $E_i:\mathbb C^{d_i\times d_i}\to\mathbb R^{2d_i\times2d_i}$, fixed before any state or measurement, such that
--
--   1. $M(\rho)$ is an RQT state for every QT state $\rho$;
--   2. each $E_i$ sends QT effects to RQT effects and QT POVMs to RQT POVMs;
--   3. for every QT state $\rho$ and Hermitian local $A_i$,
--   $$
--   \operatorname{Re}\operatorname{tr}\big[\rho\,(A_1\otimes_K\cdots\otimes_KA_n)\big]=\operatorname{tr}\big[M(\rho)\,(E_1(A_1)\otimes_K\cdots\otimes_KE_n(A_n))\big].
--   $$
--
--   Every single-source Bell-type QT correlation is reproduced by an RQT model with local measurements and dimension $\prod_i2d_i$.
--
--   Differences from the source:
--   - reading: '$\{E_X(X_{\alpha|\mu})\}_\mu$ is a valid RQT POVM' → each $E_i$ maps every POVM $\{A_a\}_a$ (over its outcome index) to a real POVM; reason: the index $\mu$ is a setting; the POVM runs over the outcome $\alpha$
--   - reading: the pair $(M_{AB\dots},E_A\otimes_KE_B\otimes_K\cdots)$ injective → $M$ injective and each $E_i$ injective; $E_A\otimes_K\cdots$ applied to product effects; reason: real-linear maps of complex matrices do not tensor over $\mathbb C$; the source evaluates $E$ only on product effects (p. 15)
--   - generalization: (15) for POVM elements → (15) for all Hermitian local $A_i$; reason: POVM elements are Hermitian
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 14 (PDF p. 14), Proposition 6, eq. (15), pp. 14–15

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 6** (local QT models are sub-models of local RQT models, eq. (15), p. 14). For `n ≥ 1`
parties with complex spaces `ℂ^{dᵢ}` there are an injective real-linear `M` from operators on
`⊗ᵢ ℂ^{dᵢ}` to operators on `⊗ᵢ ℝ^{2dᵢ}` and injective real-linear local maps
`Eᵢ : ℂ^{dᵢ×dᵢ} → ℝ^{2dᵢ×2dᵢ}`, fixed before any state or measurement, such that `M` sends QT states to
RQT states, each `Eᵢ` sends QT effects to RQT effects and QT POVMs to RQT POVMs, and for every state
`ρ` and Hermitian local `Aᵢ`: `Re tr[ρ (A₁ ⊗_K ⋯ ⊗_K Aₙ)] = tr[M(ρ) (E₁(A₁) ⊗_K ⋯ ⊗_K Eₙ(Aₙ))]`. -/
theorem proposition_6 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] :
    ∃ (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (E : ∀ i, Matrix (κ i) (κ i) ℂ →ₗ[ℝ] Matrix (Fin 2 × κ i) (Fin 2 × κ i) ℝ),
      Function.Injective M ∧ (∀ i, Function.Injective (E i)) ∧
      (∀ ρ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ i (A : Matrix (κ i) (κ i) ℂ), IsEffect A → IsEffect (E i A)) ∧
      (∀ i (α : Type) [Fintype α] (F : α → Matrix (κ i) (κ i) ℂ),
        IsPOVM F → IsPOVM (fun a => E i (F a))) ∧
      ∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (A : ∀ i, Matrix (κ i) (κ i) ℂ),
        IsDensity ρ → (∀ i, (A i).IsHermitian) →
        (ρ * piKron A).trace.re = (M ρ * piKron (fun i => E i (A i))).trace := by sorry

end RealQT
