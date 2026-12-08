-- Prove2me | Theorems.hex_53.hex_b5.Thm_ChanTomoPT_lemma_8_4
-- name    : ChanTomoPT.lemma_8_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:27.585139+00:00
-- url     : https://prove2.me/theorems/53b5e388-9cb3-58f9-be50-170166d3de0a
-- title:
--   Lemma 8.4 — isometry channel tomography in Choi trace norm with O((D − d)d/ε² + d²/ε) parallel queries
-- statement:
--   Let $d\le D$ be positive integers and $\varepsilon\in(0,1)$. There is an algorithm using $O((D-d)d/\varepsilon^2+d^2/\varepsilon)$ queries in parallel to $\mathcal V\in\mathbf{ISO}_{d,D}$ that outputs an isometry channel $\widehat{\mathcal V}$ with $\|\frac1dC_{\mathcal V}-\frac1dC_{\widehat{\mathcal V}}\|_1\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - encoding: isometry channel estimate V̂ → estimates are isometries V̂ with channel V̂(·)V̂†; reason: Lean encoding
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 8.4, p. 76

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 8.4** (isometry channel tomography in Choi trace norm, adapted from [YMM25];
arXiv:2604.17369v2, Lemma 8.4, p. 76). Let `d ≤ D` be positive integers and `ε ∈ (0, 1)`. There is
an algorithm using `n = O((D − d) d / ε² + d² / ε)` queries to an isometry channel
`V ∈ ISO_{d,D}` that outputs an isometry channel estimate `V̂` with
`‖(1/d) C_V − (1/d) C_V̂‖₁ ≤ ε` with probability `≥ 2/3`; it uses the queries in parallel.

One absolute constant `C`, chosen before `d, D, ε`; estimates are isometries `ℂ^d → ℂ^D`. -/
theorem lemma_8_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ d D : ℕ, 0 < d → d ≤ D → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ n : ℕ, (n : ℝ) ≤ C * (((D : ℝ) - d) * d / ε ^ 2 + (d : ℝ) ^ 2 / ε) ∧
        ParTomography (ISO d D) (Est := Matrix (Fin D) (Fin d) ℂ) IsIsometry
          (fun Vh E => choiDist E (isoChan Vh)) ε n := by sorry

end ChanTomoPT
