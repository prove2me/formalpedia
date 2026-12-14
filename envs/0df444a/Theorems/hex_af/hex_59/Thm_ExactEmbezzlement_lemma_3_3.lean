-- Prove2me | Theorems.hex_af.hex_59.Thm_ExactEmbezzlement_lemma_3_3
-- name    : ExactEmbezzlement.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:02.135485+00:00
-- url     : https://prove2.me/theorems/af599e06-c305-55b7-a568-03254e83efe4
-- title:
--   Lemma 3.3 — word identities $R_\mu^*R_\nu\psi=(\alpha_\nu/\alpha_\mu)T_\nu^*T_\mu\psi$
-- statement:
--   Let $(R,T,\psi)$ be a bipartite exact embezzlement protocol for $\varphi$ in $(M,M',H)$. For all finite words $\mu,\nu$,
--   $$R_\mu^*R_\nu\psi=\frac{\alpha_\nu}{\alpha_\mu}T_\nu^*T_\mu\psi,\qquad T_\mu^*T_\nu\psi=\frac{\alpha_\nu}{\alpha_\mu}R_\nu^*R_\mu\psi .$$
--   With $Q=PP'$ ($P$, $P'$ the support projections of the marginals on $M$, $M'$), $V_i=QR_{i0}^*Q$ and $W_j=QT_{j0}^*Q$, also $V_\mu V_\nu^*\psi=\frac{\alpha_\nu}{\alpha_\mu}W_\nu W_\mu^*\psi$ and $W_\mu W_\nu^*\psi=\frac{\alpha_\nu}{\alpha_\mu}V_\nu V_\mu^*\psi$.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 3.3, p. 19 (PDF page 19)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Lemma 3.3 (arXiv:2605.22713v2, p. 19): for a bipartite protocol and words `μ, ν`,
`R_μ^* R_ν ψ = (α_ν/α_μ) T_ν^* T_μ ψ` and `T_μ^* T_ν ψ = (α_ν/α_μ) R_ν^* R_μ ψ`; with `Q = PP'` and
`V_i = Q R_{i0}^* Q`, `W_j = Q T_{j0}^* Q`, `V_μ V_ν^* ψ = (α_ν/α_μ) W_ν W_μ^* ψ` and
`W_μ W_ν^* ψ = (α_ν/α_μ) V_ν V_μ^* ψ`. -/
theorem lemma_3_3 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    let Rw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => R i φ.zero)
    let Tw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => T i φ.zero)
    let Q := qProj M ψ
    let Vw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => Q * star (R i φ.zero) * Q)
    let Ww : List (Fin d) → H →L[ℂ] H := wordProd (fun j => Q * star (T j φ.zero) * Q)
    ∀ μ ν : List (Fin d),
      (star (Rw μ) * Rw ν) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (star (Tw ν) * Tw μ) ψ ∧
      (star (Tw μ) * Tw ν) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (star (Rw ν) * Rw μ) ψ ∧
      (Vw μ * star (Vw ν)) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (Ww ν * star (Ww μ)) ψ ∧
      (Ww μ * star (Ww ν)) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (Vw ν * star (Vw μ)) ψ := by sorry

end ExactEmbezzlement
