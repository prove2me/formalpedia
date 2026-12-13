-- Prove2me | Theorems.hex_b4.hex_d4.Thm_SqueezeSense_lemma_38
-- name    : SqueezeSense.lemma_38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:08.183401+00:00
-- url     : https://prove2.me/theorems/b4d43509-e48c-5720-bc47-4d7edb6f6e57
-- title:
--   Lemma 38 — lower bound in the simplified access model (CV Learning Parity)
-- statement:
--   Let $T\in\mathbb N_+$ and $z\ge1$. If a protocol in the simplified access model solves Problem 26 with the CV Learning Parity block laws (uniform on $C_s$) with success probability at least $2/3$ using total sensing time $nT$, then
--   $$n\ge\frac13\exp\Big(\frac{e^{-3z^2}\,T}{90}\Big).$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 38, p. 82

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 38: for `T ≥ 1`, `z ≥ 1`, if a protocol of the simplified access model solves Problem 26
with the CV Learning Parity block laws (uniform on `C_s`) with success probability at least `2/3`
using total sensing time `nT`, then `n ≥ (1/3) exp(e^{-3z²} T / 90)`. -/
theorem lemma_38 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (n : ℕ)
    (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F (parityLaw T)) :
    (1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) ≤ n := by sorry

end SqueezeSense
