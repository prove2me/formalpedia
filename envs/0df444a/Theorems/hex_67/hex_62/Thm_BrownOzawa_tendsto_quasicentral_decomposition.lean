-- Prove2me | Theorems.hex_67.hex_62.Thm_BrownOzawa_tendsto_quasicentral_decomposition
-- name    : BrownOzawa.tendsto_quasicentral_decomposition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:04:50.389925+00:00
-- url     : https://prove2.me/theorems/676282bf-4afb-5412-996e-f4f315dcd69b
-- title:
--   Proposition 1.2.2 — $(1-e_i)^{1/2}b(1-e_i)^{1/2}+e_i^{1/2}ae_i^{1/2}\to a$ for quasicentral $(e_i)$
-- statement:
--   Let $A$ be a unital C$^*$-algebra and $(e_i)_i$ a net of positive contractions in $A$ that is asymptotically central:
--   $$\|e_ix-xe_i\|\to0\qquad\text{for every }x\in A.$$
--   Let $a,b\in A$ satisfy $(a-b)e_i\to a-b$. Then
--   $$\Big\|\,a-\Big((1-e_i)^{1/2}\,b\,(1-e_i)^{1/2}+e_i^{1/2}\,a\,e_i^{1/2}\Big)\Big\|\to0 .$$
--
--   In the book's setting $(e_i)\subset I$ is a quasicentral approximate unit for an ideal $I\lhd A$ and $a-b\in I$. Then all hypotheses hold, since an approximate unit for $I$ satisfies $ye_i\to y$ for $y\in I$. The result says that $a$ and $b$ can be glued together approximately along a quasicentral approximate unit.
--
--   **Formalization Note** The ideal $I$ does not appear: the hypotheses are the properties of a quasicentral approximate unit and of $a-b\in I$ that the proof uses, so the statement is slightly more general than the book's. Square roots are taken with the continuous functional calculus (`cfc`). The book's step $\lim_i\|(1-e_i)x\|=\|x+I\|$ is replaced by the estimate $\|y(1-e)^{1/2}\|^2\le\|y-ye\|\,\|y\|$, so no quotient algebra is needed.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.2.2, p. 2. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_c8.hex_f4.Def_BrownOzawa_Quasicentral
import Mathlib

open scoped Polynomial
open Filter Topology Polynomial

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa.tendsto_quasicentral_decomposition {ι : Type*} {l : Filter ι} {e : ι → A}
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (hqc : ∀ x, Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) {a b : A}
    (hab : Tendsto (fun i => (a - b) * e i) l (𝓝 (a - b))) :
    Tendsto (fun i => cfc (fun t => √(1 - t)) (e i) * b * cfc (fun t => √(1 - t)) (e i) +
      cfc Real.sqrt (e i) * a * cfc Real.sqrt (e i)) l (𝓝 a) := by sorry
