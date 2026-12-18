-- Prove2me | Theorems.hex_75.hex_22.Thm_MixedTomoReduction_lemma_3_6
-- name    : MixedTomoReduction.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:17.076497+00:00
-- url     : https://prove2.me/theorems/7522f9d6-4d01-5a7d-af9e-5e1c6793074d
-- title:
--   Partial trace of the purification channel: $\operatorname{tr}_{Y'P'Q'}(\Phi^{d,r}_{\mathrm{Purify}}(\rho|_\lambda))=\rho|_\lambda$
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\lambda\vdash n$ an outcome of weak Schur sampling with $\ell(\lambda)\le r$, and let $\rho|_\lambda=|\lambda\rangle\langle\lambda|\otimes\frac{I_{\dim(\lambda)}}{\dim(\lambda)}\otimes\frac{\nu^d_\lambda(\rho)}{s^d_\lambda(\rho)}$ be the post-measurement state. Then
--   $$\operatorname{tr}_{Y'P'Q'}\big(\Phi^{d,r}_{\mathrm{Purify}}(\rho|_\lambda)\big)=\rho|_\lambda .$$
--
--   The purification channel does not disturb the original registers; this gives the partial-trace helper Lemma 6.2.
--
--   **Formalization Note** $\Phi^{d,r}_{\mathrm{Purify}}$ on states in the Schur basis is the Kraus map (33); its value on $\rho|_\lambda$ is the formula of Notation 3.5.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
--   - reading: λ any outcome of weak Schur sampling → λ with ℓ(λ) ≤ r; reason: the register V^r_λ of Notation 3.5 exists only for ℓ(λ) ≤ r (p. 37); this is the range in which the lemma is used (r = ℓ(λ) in Section 6.2)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 23, Lemma 3.6 (with Notation 3.5 and Eq. (33), p. 45)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 3.6 (p. 23): `tr_{Y′P′Q′}(Φ^{d,r}_Purify(ρ|λ)) = ρ|λ`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_3_6 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (T : SchurTransform d n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d)
    (hL : height L.val ≤ r) :
    traceB1 (purifySchur (r := r) (postWSS T ρ L)) = postWSS T ρ L := by sorry

end MixedTomoReduction
