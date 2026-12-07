-- Prove2me | Theorems.hex_7a.hex_fd.Thm_IncompatRoI_sdp_E4
-- name    : IncompatRoI.sdp_E4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:09.885354+00:00
-- url     : https://prove2.me/theorems/7afde82a-f7d4-59f8-88f6-5d9623e71282
-- title:
--   Eq. (E4) — the RoI is the attained value of its dual SDP
-- statement:
--   Let $n\ge1$ and let $\Lambda^{(i)}\in\mathcal C(A\to B_i)$, $i=1,\dots,n$. Let $R\simeq A$ and let $C_{B_iR}(\Lambda^{(i)})$ be the (unnormalized) Choi operators. Then
--   $$R(\{\Lambda^{(i)}\})=\max\Big\{\sum_{i=1}^n\mathrm{Tr}[X_{B_iR}C_{B_iR}(\Lambda^{(i)})]-1\Big\}$$
--   over Hermitian $V_R$ and operators $X_{B_iR}$ with
--   1. $\mathrm{Tr}[V_R]=1$,
--   2. $1_{B_1\cdots B_n}\otimes V_R\succeq\sum_{i}X_{B_iR}\otimes1_{B_{j\ne i}}$,
--   3. $X_{B_iR}\succeq0$ for every $i$,
--
--   and the maximum is attained: every feasible point has value at most $R$, and some feasible point has value exactly $R$.
--
--   This dual formulation is what the paper uses to prove the Lipschitz bound (Proposition 6) and the value of the RoI of identity channels (Proposition 2).
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: channels Λ^(i)_{A→B_i}, i = 1,…,n, and the composite system B_1⋯B_n → a `Fin n`-indexed family of linear maps into `Matrix (B i) (B i) ℂ`; B_1⋯B_n is the product type `(i : Fin n) → B i`; reason: the product of standard bases is the standard basis of the tensor product
--   - encoding: max of the SDP (E4) → two clauses: every feasible (X, V) has objective ≤ R, and some feasible (X, V) has objective = R; Tr[X C] is taken as its real part; reason: this is the definition of an attained maximum; Tr[X C] is real for Hermitian X, C
--   - encoding: R defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Appendix A.1, dual SDP (E4) for the RoI, p. 17

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Appendix A.1, dual SDP (E4)**, p. 17. For channels `Λ^(i) : A → B_i`
(`n ≥ 1`), the RoI is the attained maximum of
`Σ_i Tr[X_{B_iR} C_{B_iR}(Λ^(i))] - 1` over Hermitian `V_R` with `Tr V_R = 1`,
`1_{B_1⋯B_n} ⊗ V_R ⪰ Σ_i X_{B_iR} ⊗ 1_{B_{j≠i}}` and `X_{B_iR} ⪰ 0` (`R ≃ A`, unnormalized Choi
operators). -/
theorem sdp_E4 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (hn : 1 ≤ n)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    (∀ (X : (i : Fin n) → Matrix (B i × A) (B i × A) ℂ) (V : Matrix A A ℂ),
        V.IsHermitian → V.trace = 1 →
        (idTensor (B := B) V - ∑ i, embedLocal i (X i)).PosSemidef →
        (∀ i, (X i).PosSemidef) →
        (∑ i, ((X i * choi (Λ i)).trace).re) - 1 ≤ RoI Λ) ∧
    ∃ (X : (i : Fin n) → Matrix (B i × A) (B i × A) ℂ) (V : Matrix A A ℂ),
        V.IsHermitian ∧ V.trace = 1 ∧
        (idTensor (B := B) V - ∑ i, embedLocal i (X i)).PosSemidef ∧
        (∀ i, (X i).PosSemidef) ∧
        (∑ i, ((X i * choi (Λ i)).trace).re) - 1 = RoI Λ := by sorry

end IncompatRoI
