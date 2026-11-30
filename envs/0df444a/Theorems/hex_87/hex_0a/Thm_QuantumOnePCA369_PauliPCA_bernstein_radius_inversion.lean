-- Prove2me | Theorems.hex_87.hex_0a.Thm_QuantumOnePCA369_PauliPCA_bernstein_radius_inversion
-- name    : QuantumOnePCA369.PauliPCA.bernstein_radius_inversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:54:57.299153+00:00
-- url     : https://prove2.me/theorems/870aca91-d34f-5384-a8dc-786363058b5d
-- title:
--   Inverting the matrix Bernstein tail at $t=\frac23BL+\sqrt{2\alpha^2L}$ (Fact 3.1)
-- statement:
--   Let $d>0$, $B\ge0$, $\alpha^2>0$ and $0<\delta\le2d$. Put $L=\log(2d/\delta)$ and
--
--   $$t=\tfrac23BL+\sqrt{2\alpha^2L}.$$
--
--   Then the two-sided matrix Bernstein tail at level $t$ is at most $\delta$:
--
--   $$2d\exp\Bigl(-\frac{t^2/2}{\alpha^2+Bt/3}\Bigr)\le\delta .$$
--
--   This converts Tropp's tail bound $\Pr[\|\sum_jX_j\|_\infty\ge t]\le2d\exp\bigl(-\frac{t^2/2}{\alpha^2+Bt/3}\bigr)$ into the high-probability radius of Fact 3.1, which is used in the proof of Lemma 3.2. This version has $L=\log(2d/\delta)$ in both terms, and the inequality holds exactly as written. The paper's Fact 3.1 writes $\log(d/\delta)$ in the first term, which is slightly smaller.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Fact 3.1 (Matrix Bernstein, p. 6), citing Tropp 2012 [Tro12, Thm 1.4]: "Then for any $\delta>0$, $\|\sum_jX_j\|_\infty\le\frac23B\log(d/\delta)+\sqrt{2\alpha^2\log(2d/\delta)}$ w.p. $\ge1-\delta$." The tail form being inverted is $\Pr[\|\sum_jX_j\|\ge t]\le2d\exp\bigl(-\frac{t^2/2}{\alpha^2+Bt/3}\bigr)$ (Tropp 2012, Theorem 1.4, applied to $\pm\sum_jX_j$).

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem bernstein_radius_inversion :
    ∀ (d B α2 δ : ℝ), 0 < d → 0 ≤ B → 0 < α2 → 0 < δ → δ ≤ 2 * d → 2 * d * Real.exp (-((2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) ^ 2 / 2) / (α2 + B * (2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) / 3)) ≤ δ := by sorry

end QuantumOnePCA369.PauliPCA
