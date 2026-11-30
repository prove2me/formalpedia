-- Prove2me | Theorems.hex_cf.hex_3c.Thm_CasiniHuerta_Geometry_sphere_log_coefficient
-- name    : CasiniHuerta.Geometry.sphere_log_coefficient
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:32:48.165793+00:00
-- url     : https://prove2.me/theorems/cf3ce232-fadc-580f-9d0a-3f00d5c902b8
-- title:
--   Eq. (42) — the logarithmic coefficient $s_E = (-1)^{D/2}\gamma/2^{D-2}$ of the sphere entropy in even dimensions
-- statement:
--   Conformal extensive theory with $C\equiv c$ in even dimension $D\ge4$, $\gamma = C_D V(S^{D-2})V(S^{D-3})$. Let $A$ be the ball of radius $R>0$ in the hyperplane $\mathbb R^{D-1}$ and $S_\epsilon = \tfrac12 I(A,-A_\epsilon)$ its entropy with cutoff (29), where $-A_\epsilon = \{|y|>R+\epsilon\}$ and $I$ is the extensive mutual information (13) with $F\equiv c$. Then there are constants $a_1,\dots,a_{D-2}, c_0$ with
--   $$S_\epsilon - \sum_{k=1}^{D-2}\frac{a_k}{\epsilon^k} - s_E\log\epsilon\ \longrightarrow\ c_0\quad(\epsilon\to0^+),\qquad s_E = \frac{(-1)^{D/2}\gamma}{2^{D-2}}. \qquad (42)$$
--
--   The coefficient of $\log\epsilon$ is universal; in four dimensions it is proportional to $C(0)$, and through it to the type-$a$ conformal anomaly.
--
--   Differences from the source:
--   - reading: the coefficient of log(ε) in the entropy for a sphere → ∃ a_1, …, a_{D−2}, c_0: S_ε − Σ_{k=1}^{D−2} a_k ε^{−k} − s_E log ε → c_0 as ε → 0⁺; reason: the divergent part of the expansion consists of the powers ε^{−k}, k ≤ D − 2, and the logarithm; the coefficient is that of log ε in this expansion
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 10 (PDF 10), Section 4.5, Eq. (42)

import Mathlib
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane
import Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere

open Filter Topology

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (42), p. 10 (PDF 10). Conformal extensive theory with `C = c` in even
dimension `D ≥ 4`. The entropy `S_ε = (1/2) I(A, -A_ε)` (29) of a ball `A` of radius `R > 0` has a
logarithmically divergent term with coefficient `s_E = (-1)^{D/2} γ / 2^{D-2}`: there are constants
`a_1, …, a_{D-2}, c₀` with
`S_ε - ∑_{k=1}^{D-2} a_k ε^{-k} - s_E log ε → c₀` as `ε → 0⁺`. -/
theorem sphere_log_coefficient (D : ℕ) (hD : 4 ≤ D) (hev : Even D) (c R : ℝ) (hR : 0 < R) :
    ∃ (a : ℕ → ℝ) (c₀ : ℝ), Tendsto
      (fun ε => cutoffEntropy D (fun _ => c) (Metric.ball 0 R) ε
        - ∑ k ∈ Finset.Icc 1 (D - 2), a k / ε ^ k
        - (-1) ^ (D / 2) * gammaConst D c / 2 ^ (D - 2) * Real.log ε)
      (𝓝[>] 0) (𝓝 c₀) := by sorry

end CasiniHuerta.Geometry
