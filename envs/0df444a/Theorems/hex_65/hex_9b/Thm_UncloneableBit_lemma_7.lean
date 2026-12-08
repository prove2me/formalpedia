-- Prove2me | Theorems.hex_65.hex_9b.Thm_UncloneableBit_lemma_7
-- name    : UncloneableBit.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:10.173637+00:00
-- url     : https://prove2.me/theorems/659b0e0d-9db1-5209-ba31-c9d16a55bfc7
-- title:
--   Lemma 7: the $d^2$-dimensional volume of $\mathcal U(d)$ is $(2\pi)^{(d^2+d)/2}/((d-1)!\cdots1!)$
-- statement:
--   For every $d\ge1$, the (normalized) $d^2$-dimensional Hausdorff measure of $\mathcal U(d)\subseteq M_d(\mathbb C)\cong\mathbb R^{2d^2}$, with the Euclidean (Frobenius) metric $\|A\|^2=\operatorname{Re}\operatorname{Tr}(A^\dagger A)$, equals $\dfrac{(2\pi)^{(d^2+d)/2}}{(d-1)!(d-2)!\cdots1!}$ (the denominator is $\prod_{j=0}^{d-1}j!$). Mathlib's $\mu_H[n]$ is unnormalized ($\sum\operatorname{diam}^n$), so the Lean statement multiplies it by $\omega_n/2^n$, $\omega_n=\pi^{n/2}/\Gamma(n/2+1)$, $n=d^2$, which makes it the $n$-dimensional area.
--
--   Differences from the source:
--   - reading: the volume of U(d) seen as a d²-dimensional surface in M_d → μH[d²] of the image of U(d) in EuclideanSpace ℝ (Fin d × Fin d × Fin 2); reason: the Riemannian volume of a d²-dimensional submanifold is its d²-dimensional Hausdorff measure in the ambient Euclidean metric; the metric of M_d is the Frobenius one (d = 1 gives the unit circle, 2π)
--   - encoding: (d−1)!(d−2)!···1! → ∏_{j ∈ range d} j!; reason: the extra factor 0! = 1
--   - encoding: d²-dimensional volume → (π^{n/2}/Γ(n/2+1))/2^n · μH[n], n = d²; reason: Mathlib's μH[n] sums diam^n without the factor ω_n/2^n, so on Euclidean space it is 2^n/ω_n times Lebesgue measure; the factor makes it the standard (normalized) Hausdorff measure, i.e. the area (it is 1 at n = 1)
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 7, p. 9

import Mathlib
import Definitions.hex_4b.hex_b8.Def_UncloneableBit_UnitaryGeometry

set_option autoImplicit false

open Matrix MeasureTheory

namespace UncloneableBit

/-- Lemma 7, arXiv:2603.08916v2, p. 9: the volume of `U(d)`, seen as a `d²`-dimensional surface in
`M_d`, is `(2π)^{(d²+d)/2} / ((d − 1)!(d − 2)! ⋯ 1!)`. The volume is the normalized
`d²`-dimensional Hausdorff measure of `U(d) ⊆ M_d(ℂ) ≅ ℝ^{2d²}` with the Euclidean (Frobenius)
metric `‖A‖² = Re Tr(A†A)`. Mathlib's `μH[n]` sums `diam^n` without normalization, so it is
`2^n / ω_n` times the `n`-dimensional area (`ω_n = π^{n/2} / Γ(n/2 + 1)` the volume of the unit
`n`-ball); the statement multiplies by `ω_n / 2^n`, `n = d²`. The denominator is `∏_{j<d} j!`. -/
theorem lemma_7 (d : ℕ) (hd : 1 ≤ d) :
    ENNReal.ofReal (Real.sqrt Real.pi ^ (d ^ 2) / Real.Gamma ((d : ℝ) ^ 2 / 2 + 1) /
        (2 : ℝ) ^ (d ^ 2)) * μH[((d : ℝ) ^ 2)] (unitarySurface d) =
      ENNReal.ofReal ((2 * Real.pi) ^ (((d : ℝ) ^ 2 + d) / 2) /
        ∏ j ∈ Finset.range d, (j.factorial : ℝ)) := by sorry

end UncloneableBit
