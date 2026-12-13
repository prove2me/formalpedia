-- Prove2me | Theorems.hex_a3.hex_cf.Thm_SqueezeSense_lemma_33
-- name    : SqueezeSense.lemma_33
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:01.700018+00:00
-- url     : https://prove2.me/theorems/a3cfb3eb-bf8a-5694-a244-e801c21c2f11
-- title:
--   Lemma 33 — average $L^1$ norm of the non-zero Walsh coefficients
-- statement:
--   For a node $u$ of the $T$-time tree with $t=\tau(u)\ge2$,
--   $$\mathbb E_{\sigma\neq0}\big\|A^{(u)}_\sigma\big\|_1\le\frac{4\sqrt5\,t\,z}{\sqrt\pi\,2^{t/2}}+2e^{-t^2/2}.$$
--
--   Differences from the source:
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, b ∈ ℝ^t with a_j² + b_j² ≤ 1 (the data of such a node) and the local laws they define; reason: the local quantities of such a node depend only on (t, a, b)
--   - encoding: ‖·‖₁, ‖·‖₂ on ℝ² → Mathlib eLpNorm with p = 1, 2 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norms
-- source:
--   arXiv:2609.38678v1, Lemma 33, p. 77

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 33: for a node `u` with `t = τ(u) ≥ 2`,
`E_{σ≠0} ‖A_σ^{(u)}‖₁ ≤ 4√5 t z / (√π 2^{t/2}) + 2 e^{-t²/2}`. -/
theorem lemma_33 (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (4 * Real.sqrt 5 * t * z / (Real.sqrt Real.pi * (2 : ℝ) ^ ((t : ℝ) / 2)) +
        2 * Real.exp (-(t : ℝ) ^ 2 / 2)) := by sorry

end SqueezeSense
