-- Prove2me | Theorems.hex_53.hex_d6.Thm_HarrowThesis_WignerEckart_tHat_invariant
-- name    : HarrowThesis.WignerEckart.tHat_invariant
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:15:02.545512+00:00
-- url     : https://prove2.me/theorems/53d6a507-f222-52f6-b8c7-bd5e5e11e21a
-- title:
--   Invariance of $\hat T$ (§7.3.1, Eqs. (7.23)–(7.24)) — $\hat T|q_\mu\rangle|q_\nu\rangle:=T^\nu_{q_\nu}|q_\mu\rangle$ lies in $\mathrm{Hom}(Q^d_\mu\otimes Q^d_\nu,Q^d_\lambda)^{U_d}$
-- statement:
--   Let $\mu,\nu,\lambda\in\mathbb Z^d_{++}$ and fix orthonormal bases of $Q^d_\mu,Q^d_\nu,Q^d_\lambda$. Let $T^\nu=\{T^\nu_{q_\nu}\}\subset\mathrm{Hom}(Q^d_\mu,Q^d_\lambda)$ be an irreducible tensor operator, i.e. (Eq. (7.21)) for all $U\in U_d$,
--   $$q_\lambda(U)\,T^\nu_{q_\nu}\,q_\mu(U)^{-1}=\sum_{q'_\nu}\langle q'_\nu|q_\nu(U)|q_\nu\rangle\,T^\nu_{q'_\nu}.$$
--   Then the linear operator $\hat T:Q^d_\mu\otimes Q^d_\nu\to Q^d_\lambda$ with $\hat T|q_\mu\rangle|q_\nu\rangle:=T^\nu_{q_\nu}|q_\mu\rangle$ (Eq. (7.23)) is $U_d$-invariant: $q_\lambda(U)\,\hat T=\hat T\,(q_\mu(U)\otimes q_\nu(U))$ for all $U\in U_d$.
--
--   Differences from the source:
--   - generalization: the bases Q^d_μ, Q^d_ν, Q^d_λ of the irreps (Gel'fand–Zetlin bases in Chapter 7) → arbitrary orthonormal bases bMu, bNu, bLambda; reason: the claim is basis-independent; choosing the Gel'fand–Zetlin bases gives the source statement
--   - generalization: U_d with d ≥ 1 (U_d acts on ℂ^d) → every d ≥ 0; reason: at d = 0 the group is trivial and every shape is empty, so each Schur module is ℂ and the claim holds; for d ≥ 1 the statement is the source's
--   - encoding: operators T^ν_{q_ν}, T̂ and q(U)^{-1} → matrices in the chosen bases (t qNu : Matrix L M ℂ, T̂ : Matrix L (M × N) ℂ, irrepMatrix for ⟨q′|q(U)|q⟩, conjugate transpose for the inverse of the unitary matrix), membership in the published intertwinerSpace; reason: same conventions as the goal theorem it supports; q_λ(U) T̂ [q_μ(U)^{-1} ⊗ q_ν(U)^{-1}] = T̂ (Eq. (7.24)) is equivalent to q_λ(U) T̂ = T̂ (q_μ(U) ⊗ q_ν(U))
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, invariance of T̂ (unnumbered, §7.3.1, Eqs. (7.23)–(7.24)), p. 149

import Mathlib
import Definitions.hex_d3.hex_b5.Def_QAlgorithms_Papers_Independent_Gap48_P28

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HarrowThesis.WignerEckart

open QAlgorithms.Papers.Independent.Gap48.P28
open scoped Matrix Kronecker

/-- Harrow, arXiv:quant-ph/0512255v1, invariance of `T̂` (unnumbered, §7.3.1, Eqs. (7.23)–(7.24),
p. 149). Fix orthonormal bases of the polynomial irreps `Q^d_μ`, `Q^d_ν`, `Q^d_λ`
(`irrepMatrix` gives `⟨q'|q^d(U)|q⟩`). If the operators `T^ν_{q_ν} : Q^d_μ → Q^d_λ` transform by
Eq. (7.21), `q_λ(U) T^ν_{q_ν} q_μ(U)^{-1} = Σ_{q'_ν} ⟨q'_ν|q_ν(U)|q_ν⟩ T^ν_{q'_ν}` for all
`U ∈ U_d`, then the operator `T̂ : Q^d_μ ⊗ Q^d_ν → Q^d_λ`, `T̂|q_μ⟩|q_ν⟩ := T^ν_{q_ν}|q_μ⟩`
(Eq. (7.23)), lies in `Hom(Q^d_μ ⊗ Q^d_ν, Q^d_λ)^{U_d}`. -/
theorem tHat_invariant (d nMu nNu nLambda : ℕ)
    (mu : QAlgorithms.Schur.Partition d nMu)
    (nu : QAlgorithms.Schur.Partition d nNu)
    (lambda : QAlgorithms.Schur.Partition d nLambda)
    {M N L : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (bMu : OrthonormalBasis M ℂ (QAlgorithms.Schur.schurModule mu))
    (bNu : OrthonormalBasis N ℂ (QAlgorithms.Schur.schurModule nu))
    (bLambda : OrthonormalBasis L ℂ (QAlgorithms.Schur.schurModule lambda))
    (t : N → Matrix L M ℂ)
    (hCovariance : ∀ (u : Matrix.unitaryGroup (Fin d) ℂ) (qNu : N),
      irrepMatrix lambda bLambda u * t qNu * (irrepMatrix mu bMu u)ᴴ =
        ∑ qNuNext : N, (irrepMatrix nu bNu u qNuNext qNu) • t qNuNext) :
    (Matrix.of fun (qLambda : L) (p : M × N) => t p.2 qLambda p.1) ∈
      intertwinerSpace (irrepMatrix mu bMu) (irrepMatrix nu bNu)
        (irrepMatrix lambda bLambda) := by sorry

end HarrowThesis.WignerEckart
