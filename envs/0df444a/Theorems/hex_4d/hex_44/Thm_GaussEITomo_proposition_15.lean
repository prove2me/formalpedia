-- Prove2me | Theorems.hex_4d.hex_44.Thm_GaussEITomo_proposition_15
-- name    : GaussEITomo.proposition_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:02.677456+00:00
-- url     : https://prove2.me/theorems/4d44fd78-c5bb-5367-ba97-2c34fbcebe80
-- title:
--   Proposition 15 — passive implementation of heterodyne after $U_S$ (corrected: auxiliary covariance $(\mathbb 1_n\otimes Z)S^{-1}S^{-\mathsf T}(\mathbb 1_n\otimes Z)$)
-- statement:
--   Let $\rho=\rho(V,m)$ be an $n$-mode Gaussian state and $S\in\mathrm{Sp}(2n)$. Prepare the auxiliary zero-mean Gaussian state $\sigma$ with covariance matrix $(\mathbb 1_n\otimes Z)S^{-1}S^{-\mathsf T}(\mathbb 1_n\otimes Z)$, $Z=\mathrm{diag}(1,-1)$ (the Fock-basis transpose of the squeezed vacuum $U_S^{-1}|0\rangle$); interfere $\rho$ and $\sigma$ on a balanced beam splitter; perform homodyne detection of $\hat x_1,\dots,\hat x_n$ on the output arm of $\rho$ and $\hat p_{n+1},\dots,\hat p_{2n}$ on the other, and let $r=\sqrt2(x_1,p_2)$. Then $Sr$ is distributed identically to the outcome of heterodyne detection on $U_S\rho U_S^\dagger$.
--
--   Differences from the source:
--   - correction: auxiliary state $\sigma$ with covariance $S^{-1}S^{-\mathsf T}$, the squeezed vacuum $U_S^{-1}|0\rangle$ → auxiliary state with covariance $(\mathbb 1_n\otimes Z)S^{-1}S^{-\mathsf T}(\mathbb 1_n\otimes Z)$ (the Fock transpose of $U_S^{-1}|0\rangle$); reason: as printed the claim is false: by Lemma 5 the outcome is $r\sim N(m,(V+(\mathbb 1_n\otimes Z)S^{-1}S^{-\mathsf T}(\mathbb 1_n\otimes Z))/2)$, not (S138); for $n=1$, $\rho$ the vacuum, $S=R(\pi/4)\mathrm{diag}(2,1/2)R(\pi/4)^{\mathsf T}$, $\mathrm{Cov}(Sr)=\begin{pmatrix}5.078&4.922\\4.922&5.078\end{pmatrix}\ne(SS^{\mathsf T}+\mathbb 1)/2=\begin{pmatrix}1.5625&0.9375\\0.9375&1.5625\end{pmatrix}$; with the conjugated covariance (S139) holds for every $S$ (Lemma 5 and $(\mathbb 1_n\otimes Z)^2=\mathbb 1$). Cases with $(\mathbb 1_n\otimes Z)S^{-1}S^{-\mathsf T}(\mathbb 1_n\otimes Z)=S^{-1}S^{-\mathsf T}$ (e.g. diagonal $S$) are unchanged
--   - generalization: an active Gaussian unitary $U_S$ → every $S\in\mathrm{Sp}(2n)$; reason: activity is not used in the proof; the statement for active $S$ is the special case
--   - reading: "operationally equivalent" → equality of the law of $Sr$ and the heterodyne outcome law of $U_S\rho U_S^\dagger$; reason: the proposition's last sentence
--   - reading: homodyne of $\hat x$ on "one output arm" and $\hat p$ on "the other" → $\hat x$ on arm 1 (the arm of $\rho$ in the beam-splitter input) and $\hat p$ on arm 2, as in Lemma 5; reason: Lemma 5 fixes this assignment and Lemma 16, Proposition 15 and Sec. IV.B apply Lemma 5
--   - encoding: $U_S\rho U_S^\dagger$, $U_B(\rho_1\otimes\rho_2)U_B^\dagger$ and the homodyne outcome law → a state whose characteristic function is $\chi(S^{\mathsf T}\xi)$; the probability measure whose characteristic function is that of the state at the measured quadratures (`IsGaussianUnitaryImage`, `IsHomodyneXPLaw`); reason: states and probability measures are determined by their characteristic functions; $U_S^\dagger\hat RU_S=S\hat R$ (S23)
--   - encoding: $r=\sqrt2(x_1,p_2)$ with $x_1,p_2\in\mathbb R^n$ → the interleaved vector $r_{(j,0)}=\sqrt2(x_1)_j$, $r_{(j,1)}=\sqrt2(p_2)_j$; reason: the ordering in which $\mathbb 1_n\otimes Z$ acts as in (S28)-(S29)
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Proposition 15, p. 30, Eqs. (S137)-(S139)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance oscillatorTensor)

namespace GaussEITomo

/-- **Proposition 15 (passive implementation of heterodyne after an active Gaussian unitary),
corrected auxiliary state.** arXiv:2508.14979v2, Proposition 15, p. 30, Eqs. (S137)-(S139).

Let `ρ = ρ(V, m)` be an `n`-mode Gaussian state and `S ∈ Sp(2n)`. Prepare the auxiliary
zero-mean Gaussian state `σ` with covariance `(𝟙ₙ ⊗ Z) S⁻¹ S⁻ᵀ (𝟙ₙ ⊗ Z)` (the Fock-basis
transpose of the squeezed vacuum `U_S⁻¹|0⟩`), interfere `ρ` (arm 1) and `σ` (arm 2) on the
balanced beam splitter (`τ = U_B (ρ ⊗ σ) U_B†`), homodyne `x̂` on arm 1 and `p̂` on arm 2
(outcome law `μ`), and let `r = √2(x₁, p₂)`. Then `S r` has the law of heterodyne detection on
`U_S ρ U_S†` (`τS`).

**Formalization Note.** As printed, the auxiliary covariance is `S⁻¹S⁻ᵀ`; by Lemma 5 the outcome
is then `N(m, (V + (𝟙ₙ⊗Z) S⁻¹S⁻ᵀ (𝟙ₙ⊗Z))/2)`, not `N(m, (V + S⁻¹S⁻ᵀ)/2)` as (S138) asserts, and
the printed claim fails (n = 1, vacuum `ρ`, `S = R(π/4) diag(2, 1/2) R(π/4)ᵀ`). The statement
here uses the auxiliary covariance `(𝟙ₙ⊗Z) S⁻¹S⁻ᵀ (𝟙ₙ⊗Z)`, for which (S139) holds for every
symplectic `S`. "Operationally equivalent" is read as equality of the outcome laws. -/
theorem proposition_15 (n : ℕ) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V)
    (S : OscillatorCovariance (Fin n)) (hS : IsSymplectic S)
    (σ : State (Occupation (Fin n)))
    (hσ : GaussianAt σ.coefficients 0 (zflip (Fin n) * S⁻¹ * S⁻¹.transpose * zflip (Fin n)))
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n))) (hτS : IsGaussianUnitaryImage S ρ.coefficients τS.coefficients) :
    μ.map (fun y => S.mulVec (Real.sqrt 2 • y)) = hetLaw τS.coefficients := by sorry

end GaussEITomo
