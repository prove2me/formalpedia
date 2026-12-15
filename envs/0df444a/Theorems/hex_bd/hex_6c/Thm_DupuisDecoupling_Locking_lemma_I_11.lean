-- Prove2me | Theorems.hex_bd.hex_6c.Thm_DupuisDecoupling_Locking_lemma_I_11
-- name    : DupuisDecoupling.Locking.lemma_I_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:04.237556+00:00
-- url     : https://prove2.me/theorems/bd6cca1f-7d62-5783-bc93-1e253c4a25ec
-- title:
--   Lemma I.11 (corrected: $0<\varepsilon\le1$ or $4\le\varepsilon\le5$) — existence of $\varepsilon$-nets of size $(5/\varepsilon)^{2|A|}$
-- statement:
--   For every $\varepsilon$ with $0<\varepsilon\le1$ or $4\le\varepsilon\le5$, and every Hilbert space $A$ of dimension $|A|$ there exists an $\varepsilon$-net $\mathfrak N\subseteq A$ (Definition I.1) of size $|\mathfrak N|\le(5/\varepsilon)^{2|A|}$.
--
--   Differences from the source:
--   - correction: every ε (no range stated) → 0 < ε ⩽ 1 or 4 ⩽ ε ⩽ 5; reason: false for ε > 5 and |A| ⩾ 1: (5/ε)^{2|A|} < 1 forces 𝔑 = ∅, which covers no unit vector; false for |A| = 1 and 5/√2 < ε < 4: (5/ε)² < 2 allows one point φ, and ψ = −φ has ‖ψ − φ‖₂ = 2 > ε/2 (the ket distance of Definition I.1 is not phase-invariant); for ε ⩽ 0 no finite net exists. True for 4 ⩽ ε ⩽ 5 (one unit vector: ‖ψ − φ‖₂ ⩽ 2 ⩽ ε/2, ‖ψ − φ‖₁ ⩽ 2 ⩽ ε, 1 ⩽ (5/ε)^{2|A|}), so that range is kept. The volumetric argument of [HLSW04], from which the lemma is taken (p. xviii), gives (1 + 4/ε)^{2|A|} ⩽ (5/ε)^{2|A|} exactly when ε ⩽ 1, and the chapter uses ε ⩽ e^{−2}. Excluded without a counterexample: 1 < ε ⩽ 5/√2 for |A| = 1 and 1 < ε < 4 for |A| ⩾ 2, where the truth is not settled (HARD.md)
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.11, p. xviii

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma I.11 (Existence of small nets)** (p. xviii), corrected: `0 < ε ⩽ 1` or `4 ⩽ ε ⩽ 5`.
For any Hilbert space `A` of dimension `|A|` there exists an `ε`-net `𝔑 ⊆ A` (Definition I.1) of
size `|𝔑| ⩽ (5/ε)^{2|A|}`. (False for `ε > 5`, and for `|A| = 1`, `5/√2 < ε < 4`; the rest of
`(1, 4)` is not settled.) -/
theorem lemma_I_11 {A : Type} [Fintype A] [DecidableEq A] (ε : ℝ)
    (hε : (0 < ε ∧ ε ≤ 1) ∨ (4 ≤ ε ∧ ε ≤ 5)) :
    ∃ 𝔑 : Finset (A → ℂ), IsEpsNet ε (𝔑 : Set (A → ℂ)) ∧
      (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card A) := by sorry

end DupuisDecoupling.Locking
