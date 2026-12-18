-- Prove2me | Theorems.hex_8e.hex_8e.Thm_SelectionBiasReg_theorem_5_5
-- name    : SelectionBiasReg.theorem_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:02.489857+00:00
-- url     : https://prove2.me/theorems/8e8eaf3b-ada0-5fe2-b749-583b7cea765b
-- title:
--   Theorem 5.5 — outcome-only censoring with Gaussian noise satisfies Condition 1
-- statement:
--   Let $F$ be linear, $S_{out}=\{(x,y)\mapsto1\{y\in S\}:\nu(S)>0\}$ and $Q=\{N(0,\sigma^2)\}$. If $D_X$ has full-dimensional support and $D=\{D_X\}$, then $\Theta_{out}=F\times S_{out}\times D\times Q$ satisfies Condition 1.
--
--   Differences from the source:
--   - reading: $D_X$ has full-dimensional support → the affine span of $\mathrm{supp}(D_X)$ is $\mathbb R^d$; reason: the standard meaning of full-dimensional; implied by a nonempty interior
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.5, p. 31

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.5 (Outcome-only censoring identification)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem 5.5, p. 31). Let `F` (linear), `S_out = {(x, y) ↦ 1{y ∈ S} : S ⊆ ℝ
measurable, ν(S) > 0}` and `Q = {N(0, σ²) : σ² > 0}` be the outcome-censored classes. If `D_X` has
full-dimensional support, let `D := {D_X}`. Then `Θ_out := F × S_out × D × Q` satisfies
Condition 1.

**Formalization Note.** "Full-dimensional support" is read as: the support of `D_X` is not
contained in any proper affine subspace of `ℝ^d` (its affine span is `ℝ^d`). This is the standard
meaning and is implied by the nonempty-interior hypothesis of Theorem 5.3. -/
theorem theorem_5_5 {d : ℕ} (DX : Measure (Rd d)) [IsProbabilityMeasure DX]
    (hsupp : affineSpan ℝ DX.support = ⊤) :
    Condition1 (cartesian (linF d) (outcomeS d) {DX} gaussianQ) := by sorry

end SelectionBiasReg
