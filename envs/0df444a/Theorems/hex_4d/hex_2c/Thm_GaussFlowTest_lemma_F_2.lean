-- Prove2me | Theorems.hex_4d.hex_2c.Thm_GaussFlowTest_lemma_F_2
-- name    : GaussFlowTest.lemma_F_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:47.515501+00:00
-- url     : https://prove2.me/theorems/4d2c4dcd-f97d-5b7b-b8d9-fc2342505782
-- title:
--   Lemma F.2 — Bargmann forms $C_Ze^{\frac12z^TZz}$, $e^{-\frac12\|\alpha\|^2+\alpha^Tz}$, $C_{Z,b}e^{\frac12z^TZz+b^Tz}$ of $G_0$, $C$, $G$; $|C_Z|=\det(I-Z^\dagger Z)^{1/4}$
-- statement:
--   For every $n$: a vector is in $G_0$ iff it is a unit vector whose Bargmann function is $C\exp(\frac12z^TZz)$ for some $Z=Z^T$ with $\|Z\|_\infty<1$ and $C\ne0$ (F.3); every such $Z$ occurs; and for a unit vector of this form $|C|=\det(I-Z^\dagger Z)^{1/4}$. A vector is in $C$ iff its Bargmann function is $e^{i\theta}\exp(-\frac12\|\alpha\|^2+\alpha^Tz)$ (F.4). A vector is in $G$ iff it is a unit vector with Bargmann function $C\exp(\frac12z^TZz+b^Tz)$, $Z=Z^T$, $\|Z\|_\infty<1$, $b\in\mathbb C^n$, $C\ne0$ (F.5); every such $(Z,b)$ occurs.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: $\|Z\|_\infty<1$; 'up to a global phase' → $I-Z^\dagger Z$ positive definite; the phase is absorbed in the constant $C$ (resp. $e^{i\theta}$); reason: equivalent conditions
-- source:
--   arXiv:2609.40270v1, Lemma F.2, p. 67

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
open scoped ComplexOrder
/-- **Lemma F.2** (Gaussian coordinates), arXiv:2609.40270v1, p. 67.
Up to a global phase the normalized Bargmann functions of the centered, coherent and arbitrary pure
Gaussian families are `g_Z(z) = C_Z exp(½ zᵀZz)` (F.3), `c_α(z) = exp(−½‖α‖² + αᵀz)` (F.4) and
`g_{Z,b}(z) = C_{Z,b} exp(½ zᵀZz + bᵀz)` (F.5), `Z = Zᵀ`, `‖Z‖_∞ < 1`, `b, α ∈ ℂⁿ`; every such `Z`
(and `b`) occurs; the constants are nonzero with `|C_Z| = det(I − Z†Z)^{1/4}`.
`‖Z‖_∞ < 1` is written `I − Z†Z ≻ 0`. -/
theorem lemma_F_2 (n : ℕ) :
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Gb0 n ↔ ‖ψ‖ = 1 ∧ ∃ Z : Matrix (Fin n) (Fin n) ℂ,
      Z.transpose = Z ∧ (1 - Z.conjTranspose * Z).PosDef ∧ ∃ C : ℂ, C ≠ 0 ∧
        ∀ z : Fin n → ℂ, bargmann ψ z = C * Complex.exp ((1 / 2) * ∑ i, ∑ j, z i * Z i j * z j)) ∧
    (∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.transpose = Z → (1 - Z.conjTranspose * Z).PosDef →
      ∃ ψ ∈ Gb0 n, ∃ C : ℂ,
        ∀ z : Fin n → ℂ, bargmann ψ z = C * Complex.exp ((1 / 2) * ∑ i, ∑ j, z i * Z i j * z j)) ∧
    (∀ (ψ : Ell2 (Fin n → ℕ)) (Z : Matrix (Fin n) (Fin n) ℂ) (C : ℂ), ‖ψ‖ = 1 →
      Z.transpose = Z → (1 - Z.conjTranspose * Z).PosDef →
      (∀ z : Fin n → ℂ, bargmann ψ z = C * Complex.exp ((1 / 2) * ∑ i, ∑ j, z i * Z i j * z j)) →
      ‖C‖ = ((1 - Z.conjTranspose * Z).det.re) ^ ((1 : ℝ) / 4)) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Coh n ↔ ∃ θ : ℝ, ∃ α : Fin n → ℂ, ∀ z : Fin n → ℂ,
      bargmann ψ z = Complex.exp (θ * Complex.I) *
        Complex.exp (-(∑ j, (‖α j‖ ^ 2 : ℝ)) / 2 + ∑ j, α j * z j)) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ψ ∈ Gb n ↔ ‖ψ‖ = 1 ∧ ∃ Z : Matrix (Fin n) (Fin n) ℂ, ∃ b : Fin n → ℂ,
      Z.transpose = Z ∧ (1 - Z.conjTranspose * Z).PosDef ∧ ∃ C : ℂ, C ≠ 0 ∧
        ∀ z : Fin n → ℂ, bargmann ψ z =
          C * Complex.exp ((1 / 2) * ∑ i, ∑ j, z i * Z i j * z j + ∑ j, b j * z j)) ∧
    (∀ (Z : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ), Z.transpose = Z →
      (1 - Z.conjTranspose * Z).PosDef → ∃ ψ ∈ Gb n, ∃ C : ℂ, ∀ z : Fin n → ℂ,
        bargmann ψ z = C * Complex.exp ((1 / 2) * ∑ i, ∑ j, z i * Z i j * z j + ∑ j, b j * z j)) := by sorry

end GaussFlowTest
