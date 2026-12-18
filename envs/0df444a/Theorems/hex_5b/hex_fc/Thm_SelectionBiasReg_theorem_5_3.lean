-- Prove2me | Theorems.hex_5b.hex_fc.Thm_SelectionBiasReg_theorem_5_3
-- name    : SelectionBiasReg.theorem_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:04.278096+00:00
-- url     : https://prove2.me/theorems/5bfc838d-eee7-51d6-b5bf-6a431c49eec8
-- title:
--   Theorem 5.3 — Heckman's Cartesian class satisfies Condition 1
-- statement:
--   Let $F$ be linear, $S$ the Heckman probit selectors and $Q=\{N(0,\sigma^2):\sigma>0\}$. If the support of $D_X$ has nonempty interior in $\mathbb R^d$ and $D=\{D_X\}$, then $\Theta_H=F\times S\times D\times Q$ satisfies Condition 1.
--
--   Differences from the source:
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.3, p. 27

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.3 (Heckman Model Identification)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem 5.3, p. 27). Let `F`, `S`, `Q` be the Heckman concept classes (linear
outcome equation, probit selection functions `Φ((v⊤x/σ′ + ρ(y − w⊤x)/σ)/√(1 − ρ²))`, noises
`N(0, σ²)`). Assume the covariate distribution `D_X` has support with nonempty interior in `ℝ^d`
and let `D := {D_X}`. Then Condition 1 holds for `Θ_H := F × S × D × Q`. -/
theorem theorem_5_3 {d : ℕ} (DX : Measure (Rd d)) [IsProbabilityMeasure DX]
    (hsupp : (interior DX.support).Nonempty) :
    Condition1 (cartesian (linF d) (heckmanS d) {DX} gaussianQ) := by sorry

end SelectionBiasReg
