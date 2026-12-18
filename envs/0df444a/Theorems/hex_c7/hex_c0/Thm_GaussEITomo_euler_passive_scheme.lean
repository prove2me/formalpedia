-- Prove2me | Theorems.hex_c7.hex_c0.Thm_GaussEITomo_euler_passive_scheme
-- name    : GaussEITomo.euler_passive_scheme
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:52.805485+00:00
-- url     : https://prove2.me/theorems/c7c0d004-c1c1-5070-bf3e-cc1bd152c243
-- title:
--   Sec. IV.B (unnumbered) — Euler-decomposition passive scheme: $O_1Zr$ has the heterodyne law of $U_S\rho U_S^\dagger$, $S=O_1ZO_2$
-- statement:
--   Let $\rho=\rho(V,m)$ be an $n$-mode Gaussian state and $S=O_1ZO_2$ with $O_1,O_2$ symplectic orthogonal and $Z=\mathrm{diag}(z_1,1/z_1,\dots,z_n,1/z_n)$, $z_j>0$. Prepare the squeezed vacuum $U_Z^\dagger|0\rangle$; apply the passive $U_{O_2}$ to $\rho$; interfere the result with the auxiliary state at a balanced beam splitter; homodyne $\hat x$ on the arm of $\rho$ and $\hat p$ on the other, $r=\sqrt2(x_1,p_2)$. Then $O_1Zr$ is distributed as the outcome of heterodyne detection on $U_S\rho U_S^\dagger$.
--
--   Differences from the source:
--   - encoding: the squeezed vacuum $U_Z^\dagger|0\rangle$ → $U_{Z^{-1}}|0\rangle\langle0|U_{Z^{-1}}^\dagger$ (`IsGaussianUnitaryImage` of the published vacuum under $Z^{-1}$); reason: $U_Z^\dagger=U_{Z^{-1}}$ up to a phase, which does not change the state
--   - reading: "the same Gaussian distribution as the result of heterodyne measurements on $U_S\rho U_S^\dagger$" → equality with the heterodyne outcome law (`hetLaw`) of $U_S\rho U_S^\dagger$; reason: the claim of the scheme
--   - reading: homodyne of $\hat x$ on "one output arm" and $\hat p$ on "the other" → $\hat x$ on arm 1 (the arm of $\rho$ in the beam-splitter input) and $\hat p$ on arm 2, as in Lemma 5; reason: Lemma 5 fixes this assignment and Lemma 16, Proposition 15 and Sec. IV.B apply Lemma 5
--   - encoding: $U_S\rho U_S^\dagger$, $U_B(\rho_1\otimes\rho_2)U_B^\dagger$ and the homodyne outcome law → a state whose characteristic function is $\chi(S^{\mathsf T}\xi)$; the probability measure whose characteristic function is that of the state at the measured quadratures (`IsGaussianUnitaryImage`, `IsHomodyneXPLaw`); reason: states and probability measures are determined by their characteristic functions; $U_S^\dagger\hat RU_S=S\hat R$ (S23)
--   - encoding: $r=\sqrt2(x_1,p_2)$ with $x_1,p_2\in\mathbb R^n$ → the interleaved vector $r_{(j,0)}=\sqrt2(x_1)_j$, $r_{(j,1)}=\sqrt2(p_2)_j$; reason: the ordering in which $\mathbb 1_n\otimes Z$ acts as in (S28)-(S29)
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Sec. IV.B (unnumbered result), pp. 30-31, Eqs. (S140)-(S141)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance oscillatorTensor)

namespace GaussEITomo

/-- **Alternative passive measurement scheme via the Euler decomposition.**
arXiv:2508.14979v2, Sec. IV.B (unnumbered result), pp. 30-31, Eqs. (S140)-(S141).

Let `ρ = ρ(V, m)` be an `n`-mode Gaussian state and `S = O₁ Z O₂` with `O₁, O₂` symplectic
orthogonal and `Z = diag(z₁, 1/z₁, …, zₙ, 1/zₙ)`, `z_j > 0`. Prepare the squeezed vacuum
`σ = U_Z† |0⟩⟨0| U_Z = U_{Z⁻¹} |0⟩⟨0| U_{Z⁻¹}†`; apply the passive `U_{O₂}` to `ρ` (giving `ρ′`);
interfere `ρ′` (arm 1) with `σ` (arm 2) at the balanced beam splitter (`τ`); homodyne `x̂` on
arm 1 and `p̂` on arm 2 (outcome law `μ`), `r = √2(x₁, p₂)`. Then `O₁ Z r` has the law of
heterodyne detection on `U_S ρ U_S†` (`τS`). -/
theorem euler_passive_scheme (n : ℕ) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V)
    (O₁ O₂ : OscillatorCovariance (Fin n)) (hO₁ : IsSymplecticOrthogonal O₁)
    (hO₂ : IsSymplecticOrthogonal O₂) (z : Fin n → ℝ) (hz : ∀ j, 0 < z j)
    (σ : State (Occupation (Fin n)))
    (hσ : IsGaussianUnitaryImage (squeezeDiag z)⁻¹ (AgnGaussTomo.vacuum n) σ.coefficients)
    (ρ' : State (Occupation (Fin n))) (hρ' : IsGaussianUnitaryImage O₂ ρ.coefficients ρ'.coefficients)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ'.coefficients σ.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ)
    (τS : State (Occupation (Fin n)))
    (hτS : IsGaussianUnitaryImage (O₁ * squeezeDiag z * O₂) ρ.coefficients τS.coefficients) :
    μ.map (fun y => O₁.mulVec ((squeezeDiag z).mulVec (Real.sqrt 2 • y))) =
      hetLaw τS.coefficients := by sorry

end GaussEITomo
