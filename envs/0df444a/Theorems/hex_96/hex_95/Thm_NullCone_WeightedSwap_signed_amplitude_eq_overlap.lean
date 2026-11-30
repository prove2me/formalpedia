-- Prove2me | Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap
-- name    : NullCone.WeightedSwap.signed_amplitude_eq_overlap
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:40:47.706491+00:00
-- url     : https://prove2.me/theorems/9695a563-1467-5139-bbeb-3a18c0b55300
-- title:
--   Signed swap amplitude on arbitrary finite two-area cuts
-- statement:
--   Fix two positive weights $w_0,w_1$, a relative complex boost factor $z$, and finite sets $A,B$ of labels in the two area bands. In each paired block the cut vector has entries $\sqrt{w_0}\mathbf 1_A$ and $\sqrt{w_1}\mathbf 1_B$. Let $\delta$ be the change of the negative-swap expectation on the normalized fully retained reference pair. Subtract $\delta/2$ times the cut mass from the unnormalized swap change to define $Z(A,B)$. Then
--   $$
--   \delta=\frac{2\sqrt{w_0}\sqrt{w_1}(1-\operatorname{Re}z)}{w_0+w_1},\qquad
--   Z(A,B)=\delta\left((w_0+w_1)|A\cap B|-\frac{w_0|A|+w_1|B|}{2}\right).
--   $$
--   This finite calculation applies to any label type and keeps the same reference pair when the cut varies. It gives a common lemma for unequal-weight prefix cuts and equal-rank cuts.
-- source:
--   Xinjun Wang, §3, equations (5)–(8), https://doi.org/10.5281/zenodo.24571102. Generalized to arbitrary finite label sets, using the equal-rank SHIN09 supplement, https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/pull/1.

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Tactic.Ring
open Finset NullCone.WeightedSwap
open scoped BigOperators ComplexConjugate

theorem NullCone.WeightedSwap.signed_amplitude_eq_overlap {ι : Type*} [DecidableEq ι] (w₀ w₁ : ℝ) (z : ℂ) (A B : Finset ι)
    (h₀ : 0 < w₀) (h₁ : 0 < w₁) :
    referenceResponse w₀ w₁ z =
      2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re) / (w₀ + w₁) ∧
    signedAmplitude w₀ w₁ z A B = referenceResponse w₀ w₁ z *
      ((w₀ + w₁) * ((A ∩ B).card : ℝ) - (w₀ * A.card + w₁ * B.card) / 2) := by sorry
