-- Prove2me | Theorems.hex_7c.hex_06.Thm_FourBlockIP_FPT_lemma_1_affine_interpolation
-- name    : FourBlockIP.FPT.lemma_1_affine_interpolation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:47:40.054976+00:00
-- url     : https://prove2.me/theorems/7c068529-07bc-5e6e-bf7c-4d34347d1bf8
-- title:
--   Lemma 1 of KLL: affine interpolation at affinely independent points
-- statement:
--   Let $w_1,\dots,w_\ell\in\mathbb R^m$ be affinely independent points and let $\varphi_1,\dots,\varphi_\ell\in\mathbb R$ be arbitrary values. Then there is an affine function $h:\mathbb R^m\to\mathbb R$ with
--
--   $$h(w_i)=\varphi_i\qquad(i=1,\dots,\ell).$$
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, this is applied to the affinely independent dilated points $w_i=k z_i$ with $\varphi_i=f(kz_i)$. Since an affine function respects convex combinations, $h(kz)=\sum_i\lambda_ih(kz_i)=\sum_i\lambda_if(kz_i)$ then holds automatically. The function $g=f-h$ is then studied on $kP$.
--
--   **Formalization Note** Points live in `Fin m → ℝ`; the affine function is a Mathlib affine map `(Fin m → ℝ) →ᵃ[ℝ] ℝ`; affine independence is Mathlib's `AffineIndependent ℝ w` for a family indexed by a finite type.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 6, proof of Lemma 1: 'This allows us to assume that all z_i in (3) are affinely independent and guarantees that there exists an affine function h: R^n → R so that h(k·z_i) = f(k·z_i) and h(k·z) = Σ_{i∈[ℓ]} λ_i f(k·z_i).'

import Mathlib

namespace FourBlockIP.FPT

theorem lemma_1_affine_interpolation {ι : Type} [Fintype ι] {m : ℕ} (w : ι → Fin m → ℝ)
    (hw : AffineIndependent ℝ w) (φ : ι → ℝ) :
    ∃ h : (Fin m → ℝ) →ᵃ[ℝ] ℝ, ∀ i, h (w i) = φ i := by sorry

end FourBlockIP.FPT
