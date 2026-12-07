-- Prove2me | Theorems.hex_5e.hex_08.Thm_MixedTomoReduction_lemma_3_2
-- name    : MixedTomoReduction.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:25.816488+00:00
-- url     : https://prove2.me/theorems/5e08d2ee-ef13-54b6-abd5-da82ce047395
-- title:
--   The projector onto the symmetric subspace of $(\mathbb C^d\otimes\mathbb C^r)^{\otimes n}$ in the Schur basis
-- statement:
--   Let $D=dr$ and let $U^{\otimes2}_{\mathrm{Schur}}=U^d_{\mathrm{Schur}}\otimes U^r_{\mathrm{Schur}}$ act on the $A$ and on the $B$ registers of $(\mathbb C^d\otimes\mathbb C^r)^{\otimes n}$. Then
--   $$U^{\otimes2}_{\mathrm{Schur}}\cdot\Pi^{n,D}_{\mathrm{sym}}\cdot(U^{\otimes2}_{\mathrm{Schur}})^\dagger=\sum_{\lambda\vdash n,\ \ell(\lambda)\le r}|\lambda\lambda\rangle\langle\lambda\lambda|_{YY'}\otimes|\mathrm{EPR}_\lambda\rangle\langle\mathrm{EPR}_\lambda|_{PP'}\otimes I_{QQ'}. \tag{11}$$
--
--   The symmetric subspace of the purified system is thus a direct sum of maximally entangled Specht pairs; this is the structural fact behind the random purification channel and the PGM of Appendix A.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
--   - encoding: Σ over λ ⊢ n with ℓ(λ) ≤ r → λ ranges over the diagrams labelling both Schur bases (ℓ(λ) ≤ d and ℓ(λ) ≤ r); reason: with r ≤ d these are the same diagrams
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 19, Lemma 3.2, Eq. (11)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 3.2 (p. 19), Eq. (11): `U^{⊗2}_Schur Π^{n,D}_sym (U^{⊗2}_Schur)† =
Σ_{λ⊢n, ℓ(λ)≤r} |λλ⟩⟨λλ| ⊗ |EPR_λ⟩⟨EPR_λ| ⊗ I_{QQ′}`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_3_2 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) :
    doubleU T₁ T₂ * symProjector (Fin d × Fin r) n * (doubleU T₁ T₂).conjTranspose =
      symProjSchur d r n := by sorry

end MixedTomoReduction
