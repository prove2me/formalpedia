-- Prove2me | Theorems.hex_bc.hex_73.Thm_QuantumOnePCA369_PauliPCA_lepskii_top_threshold
-- name    : QuantumOnePCA369.PauliPCA.lepskii_top_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:02.252579+00:00
-- url     : https://prove2.me/theorems/bc731eec-fc9e-560d-9f02-33535b5013bb
-- title:
--   $\beta^2_{\max}\le2^I\beta^2_{\min}$ for $I=\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$ (Algorithm 1)
-- statement:
--   Let $0<\beta^2_{\min}\le\beta^2_{\max}$ and $I=\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$. Then the largest threshold of Algorithm 1 dominates $\beta^2_{\max}$:
--
--   $$\beta^2_{\max}\ \le\ 2^I\beta^2_{\min}=\beta^2_I .$$
--
--   Consequently, whenever $\beta^2\le\beta^2_{\max}$ there is an index $i^*\le I$ with $\beta^2_{i^*}\ge\beta^2$. This is the existence claim for the index $i^*$ used in Lepskii's method (proof of Lemma 3.2).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 1 (p. 7), line 1: "Set $I=\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$", and proof of Lemma 3.2 (p. 8): "consider the smallest $i^*$ such that $\beta^2_{i^*}\ge\beta^2$, which must exist if $\beta^2\le\beta^2_{\max}$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_top_threshold :
    ∀ (bmin bmax : ℝ), 0 < bmin → bmin ≤ bmax → bmax ≤ 2 ^ (⌈Real.logb 2 (bmax / bmin)⌉₊) * bmin := by sorry

end QuantumOnePCA369.PauliPCA
