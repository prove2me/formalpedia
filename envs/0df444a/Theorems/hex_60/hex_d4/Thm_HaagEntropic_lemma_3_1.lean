-- Prove2me | Theorems.hex_60.hex_d4.Thm_HaagEntropic_lemma_3_1
-- name    : HaagEntropic.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:19.650614+00:00
-- url     : https://prove2.me/theorems/60d47187-46d1-5a0c-aeb6-3b09558a6543
-- title:
--   Lemma 3.1 — duality formula $H(F\mid M)_\Omega+H(F\mid M')_\Omega=0$ for the conditional entropy
-- statement:
--   Let $M$ be a von Neumann algebra on $H$, $F$ a finite-dimensional Hilbert space, $\mathcal F=B(F)$, and $\Omega\in F\otimes H$ a unit vector. With the conditional entropy $H(\mathcal F\mid M)_\Omega=-D(\omega_{\mathcal F\otimes M}\,\|\,\operatorname{Tr}\otimes\omega_M)$ of Eq. (23),
--   $$H(\mathcal F\mid M)_\Omega+H(\mathcal F\mid M')_\Omega=0.$$
--   In the Lean statement $K=F\otimes H$, $\mathcal F$ is a finite type I factor of $B(K)$, $M\subseteq\mathcal F'$, and the paper's $\mathcal F\otimes M'$ is $\mathcal F\vee(\mathcal F'\cap M')$; the sum is taken in $\overline{\mathbb R}$, so both terms are finite.
--
--   Differences from the source:
--   - encoding: Ω ∈ F ⊗ H, F = B(F) ⊗ 1, M a von Neumann algebra on H, M′ its commutant in B(H) → F a finite type I factor in B(K), M ⊆ F′ a von Neumann algebra on K, and M′ replaced by F′ ∩ M′ (commutant in B(K)); reason: every finite type I factor F ⊆ B(K) gives K ≅ F ⊗ H with F = B(F) ⊗ 1, F′ = 1 ⊗ B(H), and 1 ⊗ (M₀′) = F′ ∩ (1 ⊗ M₀)′; same instances
--   - encoding: D_m ∨ X ≅ D_m ⊗ X for X ⊆ C_m (Tr ⊗ ω_X, ω_{D_m} ⊗ ω_X, id ⊗ α) → explicit formulas through matrix units e_ij of D_m: y = Σ e_ij x_ij with x_ij = Σ_k e_ki y e_jk ∈ D_m′; reason: this is the identification D_m ∨ D_m′ ≅ D_m ⊗ D_m′ the paper uses; the formulas do not depend on the matrix units
--   - encoding: Araki relative entropy D(·‖·) of normal positive functionals [74, 75] → HollandsSanders.CFTBound.relEntropy (Kosaki's variational formula, natural log, EReal values in (−∞, +∞]) on the algebra as a set of operators; reason: Kosaki's formula equals Araki's relative entropy for every pair of positive normal functionals, faithful or not, normalized or not; same values
--   - encoding: H(F | M)_Ω + H(F | M′)_Ω = 0 in ℝ → the same sum in EReal; reason: an EReal sum is 0 only if both terms are finite and opposite, so the statement is not weakened by ±∞
-- source:
--   arXiv:2609.13550v2, Lemma 3.1, p. 9 (PDF page 9)

import Mathlib
import Definitions.hex_a2.hex_ea.Def_HaagEntropic_Operators

/-!
Lemma 3.1 of Liu and van Luijk, *An entropic characterization of Haag duality*,
arXiv:2609.13550v2, p. 9: the duality formula `H(F | M)_Ω + H(F | M′)_Ω = 0` for the conditional
entropy (23).

Encoding of the setting `Ω ∈ F ⊗ H`, `F = B(F) ⊗ 1`, `M ↦ 1 ⊗ M`: on the Hilbert space `K = F ⊗ H`,
`F` is a finite type I factor of `B(K)` and `M` a von Neumann algebra contained in `F′ = 1 ⊗ B(H)`;
conversely every finite type I factor `F ⊆ B(K)` gives `K ≅ F ⊗ H` with `F = B(F) ⊗ 1`. The paper's
`F ⊗ M′` (with `M′` the commutant in `B(H)`) is `F ∨ (F′ ∩ M′)` (now `M′` the commutant in `B(K)`).
-/

namespace HaagEntropic

open HollandsSanders.CFTBound

/-- Lemma 3.1 (p. 9): for a finite type I factor `F ⊆ B(K)`, a von Neumann algebra `M ⊆ F′` and a
unit vector `Ω ∈ K`, `H(F | M)_Ω + H(F | F′ ∩ M′)_Ω = 0` (in `EReal`, so both terms are finite). -/
theorem lemma_3_1 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (F : Set (K →L[ℂ] K)) (hF : IsFiniteTypeIFactor F)
    (M : VonNeumannAlgebra K) (hMF : (M : Set (K →L[ℂ] K)) ⊆ Set.centralizer F)
    (Ω : K) (hΩ : ‖Ω‖ = 1) :
    condEntropy F (M : Set (K →L[ℂ] K)) Ω
      + condEntropy F (Set.centralizer F ∩ (M.commutant : Set (K →L[ℂ] K))) Ω = 0 := by sorry

end HaagEntropic
