-- Prove2me | Theorems.hex_55.hex_f3.Thm_GaussFlowTest_lemma_F_8
-- name    : GaussFlowTest.lemma_F_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:27.700223+00:00
-- url     : https://prove2.me/theorems/55f3540b-cbea-5b10-a9cc-35b4e83b09a0
-- title:
--   Lemma F.8 — homogeneous Gaussian unitaries: group, $G_0=\{U\Omega\}$, commute with copy rotations, conjugate displacements, $G=\{D(\alpha)U\Omega\}=\{U^\dagger c_\alpha\}$
-- statement:
--   The Gaussian unitaries without displacement form a group $\mathcal G$ with: (i) $G_0=\{U\Omega:U\in\mathcal G\}$; (ii) $U^{\otimes q}$ commutes with every real orthogonal copy mixing $\Gamma(I_n\otimes O)$; (iii) the displacements $(D(\alpha)f)(z)=e^{-\|\alpha\|^2/2+\alpha^Tz}f(z-\bar\alpha)$ (F.39) are unitary, and $UD(\alpha)U^\dagger$ is a displacement up to a phase; (iv) $G=\{D(\alpha)U\Omega\}=\{U^\dagger c_\alpha\}$ (F.40), $c_\alpha=D(\alpha)\Omega$. Moreover $\mathcal G$ preserves $G_0$, and any two centered Gaussian states have nonzero inner product.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: the group $\mathcal G$ of homogeneous Gaussian unitaries → `HomGauss n`: unitaries implementing a symplectic Bogoliubov map $Ua_jU^\dagger=\frac1{\sqrt2}\sum_m(S_{jm}+iS_{n+j,m})v_m$ on finite-photon vectors (metaplectic group times phases); reason: the intertwining relation determines $U$ up to a phase; distances and rejections are phase blind
--   - encoding: $U^{\otimes q}$ commutes with $\Gamma(I_n\otimes O)$; $D(\alpha)$ → a unitary $V$ with $V(\otimes_a\psi_a)=\otimes_aU\psi_a$ exists and maps every pair $(F,\Gamma(O)F)$ to $(VF,\Gamma(O)VF)$; $D(\alpha)$ through the Bargmann relation (F.39); reason: same operators
-- source:
--   arXiv:2609.40270v1, Lemma F.8, p. 71

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.8** (Gaussian unitaries without displacement), arXiv:2609.40270v1, p. 71.
The homogeneous Gaussian unitaries `𝒢` form a group, and: (i) `G0 = {UΩ : U ∈ 𝒢}`; (ii) `U^{⊗q}`
commutes with every real orthogonal copy mixing `Γ(I_n ⊗ O)`; (iii) the displacements (F.39) are
unitary and `U D(α) U†` is a displacement up to a phase; (iv) `G = {D(α) U Ω} = {U† c_α}` (F.40);
`𝒢` preserves `G0`; any two centered Gaussian states have nonzero inner product. -/
theorem lemma_F_8 (n : ℕ) :
    (LinearIsometryEquiv.refl ℂ (Ell2 (Fin n → ℕ)) ∈ HomGauss n ∧
      (∀ U ∈ HomGauss n, ∀ V ∈ HomGauss n, U.trans V ∈ HomGauss n) ∧
      (∀ U ∈ HomGauss n, U.symm ∈ HomGauss n)) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Gb0 n ↔ ∃ U ∈ HomGauss n, ψ = U (bvac n)) ∧
    (∀ U ∈ HomGauss n, ∀ q : ℕ, (∃ V, IsTensorPowOp q U V) ∧
      ∀ V, IsTensorPowOp q U V → ∀ O ∈ Matrix.orthogonalGroup (Fin q) ℝ,
        ∀ F G : Ell2 (Fin q → Fin n → ℕ), IsCopyRot O F G → IsCopyRot O (V F) (V G)) ∧
    (∀ α : Fin n → ℂ, ∃ D : Ell2 (Fin n → ℕ) ≃ₗᵢ[ℂ] Ell2 (Fin n → ℕ),
      ∀ f, IsDisplacement α f (D f)) ∧
    (∀ U ∈ HomGauss n, ∀ (α : Fin n → ℂ) (D : Ell2 (Fin n → ℕ) ≃ₗᵢ[ℂ] Ell2 (Fin n → ℕ)),
      (∀ f, IsDisplacement α f (D f)) → ∃ φ : ℝ, ∃ α' : Fin n → ℂ,
        ∀ f g, IsDisplacement α' f g → U (D (U.symm f)) = Complex.exp (φ * Complex.I) • g) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Gb n ↔
      ∃ α : Fin n → ℂ, ∃ U ∈ HomGauss n, IsDisplacement α (U (bvac n)) ψ) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Gb n ↔
      ∃ α : Fin n → ℂ, ∃ c, IsCoherentVec α c ∧ ∃ U ∈ HomGauss n, ψ = U.symm c) ∧
    (∀ U ∈ HomGauss n, ∀ g ∈ Gb0 n, U g ∈ Gb0 n) ∧
    (∀ g ∈ Gb0 n, ∀ g' ∈ Gb0 n, inner ℂ g g' ≠ 0) := by sorry

end GaussFlowTest
