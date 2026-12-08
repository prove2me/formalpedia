-- Prove2me | Theorems.hex_b4.hex_69.Thm_QChernoffMetric_eq_74_75
-- name    : QChernoffMetric.eq_74_75
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:35.666585+00:00
-- url     : https://prove2.me/theorems/b469e82b-71a3-5599-a31f-b1fcf9c98872
-- title:
--   Eqs. (74)-(75) — qubit local metric: $\tfrac18(dr^2/(1-r^2)+r^2d\Omega^2)$ for $r<1$, $\tfrac14d\Omega^2$ for pure states
-- statement:
--   (Eq. (74)) For $r<1$: $ds^2_{CC}=\tfrac12ds^2_{BU}=\tfrac18\big(dr^2/(1-r^2)+r^2d\Omega^2\big)$. (Eq. (75)) For pure states ($r=1$, pure variations): $ds^2_{CC}=\tfrac14d\Omega^2=ds^2_{FS}$, which coincides with $ds^2_{BU}$; it is a factor 2 larger than $\lim_{r\to1}ds^2_{CC}$ of (74) along the lines $dr=0$.
--
--   Differences from the source:
--   - encoding: spherical coordinates (r, θ, φ) → dr = r̂·v, r²dΩ² = ‖v‖² − (r̂·v)², value ‖v‖²/8 at r = 0; reason: the same quadratic form; the r = 0 value is the limit
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - encoding: D_CC maximizes the exponent over all single-copy generalized measurements {E_b}_{b=1}^M (Eq. (32)) → QCC = infimum over all POVMs with any finite number M of outcomes (Σ M, POVM d M) of the classical coefficient; reason: the definition (32) itself; no restriction on M or to projective measurements
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
--   - reading: r = 1, "pure states" with pure variations → C² curves n(t) on the unit sphere, dΩ² = ‖n′(0)‖²; reason: variations of a pure qubit within the pure states
--   - encoding: "a factor 2 larger than lim_{r→1} ds²_CC in (74), along the lines dr = 0" → for unit n and w ⊥ n, gCC(r n, w) → ½·(‖w‖²/4) as r → 1⁻; reason: the pure value (75) along a curve with n′(0) = w is ‖w‖²/4
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eqs. (74)-(75), p. 12

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eqs. (74)-(75)** — the qubit local metric (arXiv:0708.2343v2, p. 12).
(i) Strictly mixed states, `‖r‖ < 1`, `dρ = v·σ/2`: `D_CC(ρ(r), ρ(r − tv)) = t² ds²_CC + o(t²)` and
`½[1 − F(ρ(r), ρ(r − tv))] = t² ds²_CC + o(t²)`, where
`ds²_CC = ½ ds²_BU = (1/8)(dr²/(1 − r²) + r²dΩ²)` (`gCC`; value `‖v‖²/8` at `r = 0`).
(ii) Pure states: for a unit vector `n` and every `C²` curve `n(t)` on the unit sphere with
`n(0) = n`, both `D_CC(ρ(n), ρ(n(t)))` and `1 − F(ρ(n), ρ(n(t)))` equal `t² (1/4)‖n′(0)‖² + o(t²)`:
`ds²_CC = (1/4)dΩ² = ds²_FS = ds²_BU`.
(iii) For a unit `n` and a tangent `w ⊥ n` (so `dr = 0`), the coefficient (74) at `r n` tends, as
`r → 1⁻`, to `‖w‖²/8`, one half of the pure-state value `(1/4)‖w‖²` of (75). -/
theorem eq_74_75 :
    (∀ r : Vec3, nrm3 r < 1 → ∀ v : Vec3,
      Tendsto (fun t : ℝ => -Real.log (QCC (blochState r) (blochState (r - t • v))) / t ^ 2)
          (𝓝[≠] 0) (𝓝 (gCC r v)) ∧
        Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (1 - fid (blochState r) (blochState (r - t • v))) / t ^ 2)
          (𝓝[≠] 0) (𝓝 (gCC r v))) ∧
    (∀ (n : Vec3) (nt : ℝ → Vec3), nrm3 n = 1 → ContDiff ℝ 2 nt → (∀ t, nrm3 (nt t) = 1) →
      nt 0 = n →
        Tendsto (fun t : ℝ => -Real.log (QCC (blochState n) (blochState (nt t))) / t ^ 2)
            (𝓝[≠] 0) (𝓝 (dot3 (deriv nt 0) (deriv nt 0) / 4)) ∧
          Tendsto (fun t : ℝ => (1 - fid (blochState n) (blochState (nt t))) / t ^ 2)
            (𝓝[≠] 0) (𝓝 (dot3 (deriv nt 0) (deriv nt 0) / 4))) ∧
    (∀ n w : Vec3, nrm3 n = 1 → dot3 n w = 0 →
      Tendsto (fun r : ℝ => gCC (r • n) w) (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ) * (dot3 w w / 4)))) := by sorry

end QChernoffMetric
