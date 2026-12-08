-- Prove2me | Theorems.hex_9c.hex_39.Thm_QChernoffMetric_eq_77
-- name    : QChernoffMetric.eq_77
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:47.930238+00:00
-- url     : https://prove2.me/theorems/9c39aa1c-b6f1-5f57-bede-2eaf943101e4
-- title:
--   Eq. (77) — qubit quantum Chernoff metric $\tfrac18[dr^2/(1-r^2)+2(1-\sqrt{1-r^2})d\Omega^2]$
-- statement:
--   For every qubit state $\rho=(\mathbb 1+\vec r\cdot\vec\sigma)/2$ with $r=|\vec r|<1$ and $d\rho=d\vec r\cdot\vec\sigma/2$,
--   $$ds^2_{QC}=\frac18\Big[\frac{dr^2}{1-r^2}+2\big(1-\sqrt{1-r^2}\big)d\Omega^2\Big]$$
--   (both as the second-order coefficient of $1-\min_s\mathrm{tr}[\rho^s(\rho-d\rho)^{1-s}]$ and of $D_{QC}$; $dr=\hat r\cdot d\vec r$, $r^2d\Omega^2=|d\vec r|^2-(\hat r\cdot d\vec r)^2$, value $|d\vec r|^2/8$ at $r=0$). It approaches the Fubini–Study metric $\tfrac14d\Omega^2$ as $r\to1$, and $ds^2_{CC}=\tfrac12ds^2_{BU}=ds^2_{QC}+O(r^4)$ as $r\to0$ (equal $dr^2$ coefficients, $d\Omega^2$ coefficients differing by $O(r^4)$).
--
--   Differences from the source:
--   - reading: qubit mixed states (Eq. (77) "particularized to qubit mixed states") → open Bloch ball ‖r‖ < 1; reason: dr²/(1 − r²) is singular at r = 1; pure states are treated by (75)
--   - encoding: spherical coordinates (r, θ, φ), dΩ² = dθ² + sin²θ dφ² → dr = r̂·v and r²dΩ² = ‖v‖² − (r̂·v)² for the direction v (dρ = v·σ/2); value ‖v‖²/8 at r = 0; reason: the same quadratic form; spherical coordinates are singular at r = 0, where the stated value is the limit
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
--   - reading: "It approaches the Fubini–Study metric ds²_FS for pure states" → for unit n and w ⊥ n, gQC(r n, w) → ‖w‖²/4 = (1/4)dΩ² as r → 1⁻; reason: the dΩ² coefficient (1/4)(1 − √(1 − r²)) tends to the Fubini–Study coefficient 1/4 of (75)
--   - reading: "ds²_CC = ½ ds²_BU = ds²_QC + O(r⁴)" → in the coordinates (r, θ, φ): |gCC − gQC| ≤ C r⁴ dΩ² for 0 < r < δ (the dr² coefficients coincide); reason: the O(r⁴) refers to the coefficients of the metrics in (r, θ, φ), as in Sec. V B (coefficients of |(U†dU)ᵢⱼ|²); in Cartesian components the difference is only O(r²)|v|², since dΩ² ~ |v|²/r²
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (77), p. 13

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eq. (77)** — the qubit quantum Chernoff metric (arXiv:0708.2343v2, p. 13).
(i) For every qubit state with Bloch vector `‖r‖ < 1` and every direction `v` (`dρ = v·σ/2`),
`1 − min_s tr[ρ(r)^s ρ(r − tv)^{1−s}]` and `D_QC(ρ(r), ρ(r − tv))` both equal `t² ds²_QC + o(t²)` with
`ds²_QC = (1/8)[dr²/(1 − r²) + 2(1 − √(1 − r²)) dΩ²]` (`gQC`; `dr = r̂·v`, `r²dΩ² = ‖v‖² − (r̂·v)²`;
value `‖v‖²/8` at `r = 0`).
(ii) It approaches the Fubini–Study metric `(1/4)dΩ²` for pure states: for a unit `n` and
`w ⊥ n`, `gQC(r n, w) → (1/4)‖w‖²` as `r → 1⁻`.
(iii) `ds²_CC = ½ ds²_BU = ds²_QC + O(r⁴)` as `r → 0` in the coordinates `(r, θ, φ)`: the `dr²`
coefficients coincide and the `dΩ²` coefficients differ by `O(r⁴)`, i.e.
`|gCC(r, v) − gQC(r, v)| ≤ C r⁴ dΩ²` for `0 < ‖r‖ < δ`. -/
theorem eq_77 :
    (∀ r : Vec3, nrm3 r < 1 → ∀ v : Vec3,
      Tendsto (fun t : ℝ => (1 - Qchern (blochState r) (blochState (r - t • v))) / t ^ 2)
          (𝓝[≠] 0) (𝓝 (gQC r v)) ∧
        Tendsto (fun t : ℝ => -Real.log (Qchern (blochState r) (blochState (r - t • v))) / t ^ 2)
          (𝓝[≠] 0) (𝓝 (gQC r v))) ∧
    (∀ n w : Vec3, nrm3 n = 1 → dot3 n w = 0 →
      Tendsto (fun r : ℝ => gQC (r • n) w) (𝓝[<] 1) (𝓝 (dot3 w w / 4))) ∧
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r v : Vec3, r ≠ 0 → nrm3 r < δ →
      |gCC r v - gQC r v| ≤ C * nrm3 r ^ 4 * (tangSq r v / nrm3 r ^ 2)) := by sorry

end QChernoffMetric
