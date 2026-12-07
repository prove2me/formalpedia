-- Prove2me | Theorems.hex_b1.hex_74.Thm_IntrinsicCutCost_corollary_D_4
-- name    : IntrinsicCutCost.corollary_D_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:29.634834+00:00
-- url     : https://prove2.me/theorems/b1744ddf-96ca-5ff6-bf10-13b205d20e18
-- title:
--   Corollary D.4: fixed-minor-free hardware barrier
-- statement:
--   Under the hypotheses of Theorem D.3 (code parameters $(\alpha,\eta)$, an exact circuit of Definition 2.2, maximum degree $\Delta_{hw}>0$), suppose the $N$-vertex hardware graph excludes an $h$-vertex minor and $h^{3/2}\sqrt N\le\eta n/4$. Then
--
--   $$
--   \operatorname{depth}(C)\ge\frac{\alpha\eta}{16K_\eta}\cdot\frac n{\Delta_{hw}\,h^{3/2}\sqrt N}.
--   $$
--
--   For fixed $h,\alpha,\eta$, bounded degree and $N=\Theta(n)$ this is $\Omega(\sqrt n)$; planar hardware is the case $h=5$.
--
--   **Formalization Note** The hypothesis is that the graph has no $K_h$ minor. Excluding any $h$-vertex graph as a minor implies this, so the statement covers the paper's.
--
--   Differences from the source:
--   - generalization: G_hw excludes an h-vertex minor → G_hw has no K_h minor; reason: every h-vertex graph is a subgraph of K_h, so excluding it excludes K_h; the separator theorem of Alon–Seymour–Thomas used by the proof is stated for K_h-minor-free graphs
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Corollary D.4, eq. (D.30), p. 60

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_ed.hex_d5.Def_IntrinsicCutCost_Separator

namespace IntrinsicCutCost

open Matrix

/-- Corollary D.4 (arXiv:2609.39705v2, p. 60, eq. (D.30)): under the hypotheses of Theorem D.3
(code parameters `(α, η)`, maximum degree `Δ_hw > 0`), if the `N`-vertex hardware graph has no
`K_h` minor (in particular if it excludes some `h`-vertex graph as a minor) and
`h^{3/2} √N ≤ ηn/4`, then every exact circuit satisfies
`depth(C) ≥ (αη/(16K_η)) · n/(Δ_hw h^{3/2} √N)`. -/
theorem corollary_D_4 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (α η : ℝ) (hp : HasParams C.space α η)
    (G : SimpleGraph V) (pos : D ↪ V) (hΔ : 0 < maxDeg G) (h : ℕ)
    (hminor : ¬ HasCliqueMinor G h)
    (hN : (h : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Fintype.card V) ≤ η * Fintype.card D / 4)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    α * η / (16 * Keta η) *
        (Fintype.card D / (maxDeg G * (h : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Fintype.card V))) ≤
      (c.depth : ℝ) := by sorry

end IntrinsicCutCost
