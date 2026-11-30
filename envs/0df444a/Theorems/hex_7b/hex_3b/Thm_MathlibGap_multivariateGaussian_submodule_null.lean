-- Prove2me | Theorems.hex_7b.hex_3b.Thm_MathlibGap_multivariateGaussian_submodule_null
-- name    : MathlibGap.multivariateGaussian_submodule_null
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:16.462524+00:00
-- url     : https://prove2.me/theorems/7b3b8dd9-1eaf-54b0-a4bd-3a205927dc96
-- title:
--   Gaussian measure gives no mass to proper subspaces
-- statement:
--   Let $T$ be a positive definite $l \times l$ matrix and let $X \sim N_l(0, T)$. For every linear subspace $V \subsetneq \mathbb{R}^l$,
--
--   $$
--   \mathbb{P}(X \in V) = 0.
--   $$

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

lemma multivariateGaussian_submodule_null {l : ℕ} (T : Matrix (Fin l) (Fin l) ℝ) (hT : T.PosDef)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hV : V ≠ ⊤) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T (V : Set _) = 0 := by sorry

end MathlibGap
