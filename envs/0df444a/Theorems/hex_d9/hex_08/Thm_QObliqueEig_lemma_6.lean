-- Prove2me | Theorems.hex_d9.hex_08.Thm_QObliqueEig_lemma_6
-- name    : QObliqueEig.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:28.085088+00:00
-- url     : https://prove2.me/theorems/d9088dcb-4000-53db-9ea8-98069be7dba1
-- title:
--   Lemma 6 — the numerical range is a (1+√2)-spectral set; the spectrum of a diagonalizable matrix is a ‖V‖‖V⁻¹‖-spectral set
-- statement:
--   Let $B\in\mathbb C^{N\times N}$. (1) The numerical range $\mathcal W(B)$ is a spectral set for $B$ with constant $1+\sqrt2$: $\|g(B)\|\le(1+\sqrt2)\sup_{z\in\mathcal W(B)}|g(z)|$ for every $g$ analytic on an open set containing $\mathcal W(B)$ (and $\mathcal W(B)$ is compact and contains $\mathrm{Spec}(B)$). (2) If $B=V\Lambda V^{-1}$ with $\Lambda$ diagonal and $V$ invertible, then $\mathrm{Spec}(B)$ is a spectral set for $B$ with constant $\|V\|\|V^{-1}\|$, and this constant is at least $1$ when $N\ge1$.
--
--   Differences from the source:
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1; part (2) adds the conjunct 0 < N → 1 ≤ ‖V‖‖V⁻¹‖ and part (1) has 1 + √2 ≥ 1; reason: same content; at N = 0 the constant ‖V‖‖V⁻¹‖ is 0 and only the norm inequality is meaningful
--   - encoding: B = VΛV⁻¹ with Λ diagonal → IsUnit V and B = V * diagonal d * V⁻¹; reason: V⁻¹ in the source presupposes that V is invertible
-- source:
--   arXiv:2609.40254v1, Lemma 6, p. 22

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 6** (Instances of spectral sets; arXiv:2609.40254v1, p. 22). Let `B` be a square
matrix (acting on `ℂ^N`).
1. The numerical range `W(B)` is a spectral set for `B` with constant `c = 1 + √2`.
2. If `B = VΛV⁻¹` with `Λ` diagonal (and `V` invertible), then `Spec(B)` is a spectral set for `B`
   with constant `c = ‖V‖‖V⁻¹‖`; this constant is `≥ 1` (Definition 1) for `N ≥ 1`.
Spectral sets are as in Definition 1 (p. 22): every `g` analytic on an open set containing the
set, `g(B)` the holomorphic functional calculus. -/
theorem lemma_6 (N : ℕ) :
    (∀ B : Matrix (Fin N) (Fin N) ℂ,
      IsSpectralSet (V := EuclideanSpace ℂ (Fin N))
        (numRange (V := EuclideanSpace ℂ (Fin N)) (Matrix.toEuclideanLin B)) (1 + Real.sqrt 2)
        (Matrix.toEuclideanLin B)) ∧
    (∀ (B V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V →
      B = V * Matrix.diagonal d * V⁻¹ →
      IsSpectralSet (V := EuclideanSpace ℂ (Fin N)) (spectrum ℂ B) (specNorm V * specNorm V⁻¹)
          (Matrix.toEuclideanLin B) ∧
        (0 < N → 1 ≤ specNorm V * specNorm V⁻¹)) := by sorry

end QObliqueEig
