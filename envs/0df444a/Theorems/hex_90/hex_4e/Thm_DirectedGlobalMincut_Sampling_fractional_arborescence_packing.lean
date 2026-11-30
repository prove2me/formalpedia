-- Prove2me | Theorems.hex_90.hex_4e.Thm_DirectedGlobalMincut_Sampling_fractional_arborescence_packing
-- name    : DirectedGlobalMincut.Sampling.fractional_arborescence_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:03:06.227864+00:00
-- url     : https://prove2.me/theorems/904ec4ac-acf8-50e7-8a87-f8c2bd0b01d1
-- title:
--   Fractional arborescence packing value $=$ minimum rooted cut (real weights)
-- statement:
--   Fractional arborescence packing equals the minimum rooted cut.
--
--   Let $G$ be a directed graph with root $r$ and nonnegative real arc weights $w$. A *fractional arborescence packing* is a finite family of spanning $r$-arborescences $U_i$ with weights $y_i\ge0$ whose combined load respects the arc weights:
--   $$\sum_iy_i\,\mathbf 1_{U_i}(e)\le w_e\quad\text{for every arc } e .$$
--   Its *value* is $\sum_iy_i$.
--
--   1. **Existence.** If every rooted cut has weight at least $\lambda>0$, there is a fractional packing of value exactly $\lambda$.
--   2. **Weak duality.** Every fractional packing has value at most $w(\delta^{\mathrm{in}}(S))$ for every rooted cut $S$ (nonempty, $r\notin S$).
--
--   Together, the maximum value of a fractional arborescence packing equals the minimum weight of a rooted cut. This is the real-weight, fractional form of Edmonds' packing theorem, which the proof of Theorem 1.1 uses to turn the rooted minimum cut value $\lambda$ into a point of $\mathcal A_r$ dominated by $w/\lambda$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'By Edmonds' packing theorem [Edm73], viewing weights as edge multiplicities gives lambda edge-disjoint arborescences'; fractional (real-weight) packing form with its weak-duality converse; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem fractional_arborescence_packing {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    (∀ lam : ℝ, 0 < lam → (∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) →
      ∃ (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ y i) ∧ ∑ i, y i = lam ∧
        (∀ i, IsTree G r (U i)) ∧ ∀ e, ∑ i, y i * incidence (U i) e ≤ w e) ∧
    (∀ (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ y i) →
      (∀ i, IsTree G r (U i)) → (∀ e, ∑ i, y i * incidence (U i) e ≤ w e) →
      ∀ S, IsRootedCut r S → ∑ i, y i ≤ ∑ e ∈ G.enteringArcs S, w e) := by sorry

end DirectedGlobalMincut.Sampling
