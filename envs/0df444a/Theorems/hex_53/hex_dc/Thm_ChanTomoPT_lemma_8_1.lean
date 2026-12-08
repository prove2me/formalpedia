-- Prove2me | Theorems.hex_53.hex_dc.Thm_ChanTomoPT_lemma_8_1
-- name    : ChanTomoPT.lemma_8_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:24.542915+00:00
-- url     : https://prove2.me/theorems/53dc35e6-6840-5e88-81aa-1650d1ff54d1
-- title:
--   Lemma 8.1 — isometry channel tomography in diamond norm with O(d1 d2/ε²) parallel queries
-- statement:
--   Let $d_1\le d_2$ be positive integers and $\varepsilon\in(0,1)$. There is an algorithm using $O(d_1d_2/\varepsilon^2)$ queries in parallel to an isometry channel $\mathcal V\in\mathbf{ISO}_{d_1,d_2}$ that outputs an isometry channel $\widehat{\mathcal V}$ with $\|\mathcal V-\widehat{\mathcal V}\|_\diamond\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - encoding: isometry channel estimate V̂ → estimates are isometries V̂ with channel V̂(·)V̂†; reason: Lean encoding
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 8.1, p. 72

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 8.1** (isometry channel tomography in diamond norm; arXiv:2604.17369v2, Lemma 8.1,
p. 72). Let `d1 ≤ d2` be positive integers and `ε ∈ (0, 1)`. There is an algorithm using
`O(d1 d2 / ε²)` queries to an isometry channel `V = V(·)V† ∈ ISO_{d1,d2}` that outputs an isometry
channel estimate `V̂` with `‖V − V̂‖_⋄ ≤ ε` with probability `≥ 2/3`; it uses the queries in
parallel.

One absolute constant `C`, chosen before `d1, d2, ε`; the estimates are isometries
`V̂ : ℂ^{d1} → ℂ^{d2}` (the estimate channel is `V̂(·)V̂†`). -/
theorem lemma_8_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ d1 d2 : ℕ, 0 < d1 → d1 ≤ d2 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ n : ℕ, (n : ℝ) ≤ C * d1 * d2 / ε ^ 2 ∧
        ParTomography (ISO d1 d2) (Est := Matrix (Fin d2) (Fin d1) ℂ) IsIsometry
          (fun Vh E => diamondDist E (isoChan Vh)) ε n := by sorry

end ChanTomoPT
