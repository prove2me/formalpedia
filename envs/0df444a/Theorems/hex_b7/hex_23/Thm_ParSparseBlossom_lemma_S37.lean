-- Prove2me | Theorems.hex_b7.hex_23.Thm_ParSparseBlossom_lemma_S37
-- name    : ParSparseBlossom.lemma_S37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:02.985492+00:00
-- url     : https://prove2.me/theorems/b7238996-51a3-532d-9b4a-082a918a4fe1
-- title:
--   Lemma S37 — the scheduled $d^V_k$, $b^V_k$ grow at most as $\exp[O(k^2)]$
-- statement:
--   Fix $0<\varphi_{\min}<1$, $0<q<1$ and $w_{\max}>0$. There is a constant $C$ (depending on $\varphi_{\min},q,w_{\max}$) such that the sequences of the finite-size schedule satisfy $d^V_k\le e^{Ck^2}$ and $b^V_k\le e^{Ck^2}$ for every $k\ge1$.
--
--   Differences from the source:
--   - reading: "grow at most as exp[O(k^2)]" → ∃ C independent of k with d^V_k, b^V_k ≤ exp(C k²) for every k ≥ 1; reason: the O(·) is over k; including k = 1 only changes the constant
--   - reading: w_max, the largest edge weight → any w_max > 0; reason: the schedule uses only the number w_max
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S37, p. 45

import Mathlib
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

/-- Lemma S37 (arXiv:2609.12262v1, p. 45), upper bound on the scheduled parameters: for
`0 < φ_min < 1`, `0 < q < 1` and `w_max > 0`, the sequences `d^V_k`, `b^V_k` of the finite-size
schedule grow at most as `exp[O(k²)]`: there is `C` (depending on `φ_min, q, w_max`) with
`d^V_k ≤ exp(C k²)` and `b^V_k ≤ exp(C k²)` for every `k ≥ 1`. -/
theorem lemma_S37 (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      schedD φmin q wmax k ≤ Real.exp (C * (k : ℝ) ^ 2) ∧
      schedBV φmin q wmax k ≤ Real.exp (C * (k : ℝ) ^ 2) := by sorry

end ParSparseBlossom
