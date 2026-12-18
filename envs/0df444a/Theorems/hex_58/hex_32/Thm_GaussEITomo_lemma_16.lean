-- Prove2me | Theorems.hex_58.hex_32.Thm_GaussEITomo_lemma_16
-- name    : GaussEITomo.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:46.788187+00:00
-- url     : https://prove2.me/theorems/583275f1-ccf2-5f80-abac-e53a53b2fa35
-- title:
--   Lemma 16 — beam splitter + homodyne on $\rho\otimes\rho^{\mathsf T}$ gives $r\sim N(2m,V)$
-- statement:
--   Let $\rho$ be an $n$-mode Gaussian state with first moment $m$ and covariance matrix $V$, and $\rho^{\mathsf T}$ its transpose in the Fock basis. Interfere $\rho$ and $\rho^{\mathsf T}$ at a balanced beam splitter, perform homodyne measurements of $\hat x_1,\dots,\hat x_n$ on one output arm and of $\hat p$ on the other, and let $r=\sqrt2(x_1,p_2)\in\mathbb R^{2n}$. Then $r\sim N(2m,V)$.
--
--   Differences from the source:
--   - reading: homodyne of $\hat x$ on "one output arm" and $\hat p$ on "the other" → $\hat x$ on arm 1 (the arm of $\rho$ in the beam-splitter input) and $\hat p$ on arm 2, as in Lemma 5; reason: Lemma 5 fixes this assignment and Lemma 16, Proposition 15 and Sec. IV.B apply Lemma 5
--   - encoding: $U_S\rho U_S^\dagger$, $U_B(\rho_1\otimes\rho_2)U_B^\dagger$ and the homodyne outcome law → a state whose characteristic function is $\chi(S^{\mathsf T}\xi)$; the probability measure whose characteristic function is that of the state at the measured quadratures (`IsGaussianUnitaryImage`, `IsHomodyneXPLaw`); reason: states and probability measures are determined by their characteristic functions; $U_S^\dagger\hat RU_S=S\hat R$ (S23)
--   - encoding: $r=\sqrt2(x_1,p_2)$ with $x_1,p_2\in\mathbb R^n$ → the interleaved vector $r_{(j,0)}=\sqrt2(x_1)_j$, $r_{(j,1)}=\sqrt2(p_2)_j$; reason: the ordering in which $\mathbb 1_n\otimes Z$ acts as in (S28)-(S29)
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 16, p. 31, Eq. (S146)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance oscillatorTensor)

namespace GaussEITomo

/-- **Lemma 16 (scheme with access to the transpose).** arXiv:2508.14979v2, Lemma 16, p. 31,
Eq. (S146).

Let `ρ = ρ(V, m)` be an `n`-mode Gaussian state and `ρᵀ` its transpose in the Fock basis.
Interfere `ρ` (arm 1) and `ρᵀ` (arm 2) at the balanced beam splitter `B = H ⊗ 𝟙_{2n}`
(`τ = U_B (ρ ⊗ ρᵀ) U_B†`), homodyne `x̂₁, …, x̂ₙ` on arm 1 and `p̂_{n+1}, …, p̂_{2n}` on arm 2
(outcome law `μ`), and set `r = √2(x₁, p₂)`. Then `r ∼ N(2m, V)`. -/
theorem lemma_16 (n : ℕ) (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ) :
    μ.map (fun y => Real.sqrt 2 • y) = gaussLaw ((2 : ℝ) • m) V := by sorry

end GaussEITomo
