-- Prove2me | Theorems.hex_9e.hex_29.Thm_HitRunGaps_Spectral_KV_projection_cert
-- name    : HitRunGaps.Spectral.KV.projection_cert
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.683551+00:00
-- url     : https://prove2.me/theorems/9e295a02-a43f-5891-a7b9-a4f658903163
-- title:
--   Riesz representative of $v\mapsto\langle f,\operatorname{div}v\rangle$ and the residual identities (Lemmas B.2–B.4)
-- statement:
--   Let $K\subset\mathbb R^n$ be bounded and open and let $f\in L^2(K)$ with $\int_Kf=0$. There is a matrix field $U$ in the $L^2(K)$-closure of the Jacobians of $C_c^\infty(K;\mathbb R^n)$ (`TestGradLimit`) such that, writing $G_{ij}=U_{ij}-U_{ji}$, $\|G\|^2=\sum_{i<j}\|G_{ij}\|_2^2$ and $h=f-\operatorname{tr}U$:
--   1. $\langle f,\operatorname{tr}U\rangle=\|U\|_F^2$;
--   2. $\|U\|_F^2=\|\operatorname{tr}U\|_2^2+\|G\|^2$;
--   3. $\int_K h=0$;
--   4. $\nabla h=\operatorname{div}G$ in the sense of distributions: $\int_K h\,\partial_i\varphi=\sum_j\int_K G_{ij}\,\partial_j\varphi$ for every test function $\varphi$ and every $i$.
--
--   $U=\nabla u$ is the Riesz representative of Lemma B.2 (the orthogonal projection of $f\,\mathrm{Id}$ onto the closure of test Jacobians); item 2 is Lemma B.3 and items 3–4 are Lemma B.4.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Lemmas B.2, B.3, B.4 (pp. 14–15).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem projection_cert {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (f : L2 K) (hf : centered f) :
    ∃ U : Fin n → Fin n → L2 K, TestGradLimit U ∧
      inner ℝ f (tr U) = frob U ∧
      ‖tr U‖ ^ 2 + antiEnergy (skew U) = frob U ∧
      centered (f - tr U) ∧
      GradEqDiv (f - tr U) (skew U) := by sorry

end HitRunGaps.Spectral.KV
