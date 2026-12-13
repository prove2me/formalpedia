-- Prove2me | Theorems.hex_c2.hex_29.Thm_SqueezeSense_lemma_48
-- name    : SqueezeSense.lemma_48
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:02.971682+00:00
-- url     : https://prove2.me/theorems/c229ffe1-f8b1-5f11-a733-6f2650a36122
-- title:
--   Lemma 48 — lower bound in the simplified access model (CV Hypothesis Testing)
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$, $c\in[T]$, and $p\neq q$ distributions on $\{0,1\}^T$ with matching marginals on every set of at most $T-c$ coordinates. If a protocol in the simplified access model solves the CV Hypothesis Testing problem using total sensing time $nT$, then
--   $$n\ge\frac{2}{3\|p-q\|_1}\Big(\sum_{r=0}^{c-1}\binom Tr\Big)^{-1}\exp\Big(\frac{e^{-25z^2}}{30}(T-c+1)\Big).$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
--   - encoding: decision D̂ ∈ {P, Q} → Boolean answer, false = p and true = q; reason: naming of the two hypotheses
--   - reading: 'solves the CV Hypothesis Testing problem' → each hypothesis p (answer false) and q (answer true) is identified with probability at least 2/3; reason: the success criterion of Problem 19
-- source:
--   arXiv:2609.38678v1, Lemma 48, p. 95

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 48: let `T ≥ 1`, `z ≥ 1`, `c ∈ [T]` and `p ≠ q` with matching marginals on every set of
at most `T - c` coordinates. If a protocol of the simplified access model solves the CV Hypothesis
Testing problem (answer `p` = `false`, `q` = `true`, each correct with probability at least `2/3`)
using total sensing time `nT`, then
`n ≥ (2/(3‖p - q‖₁)) (Σ_{r=0}^{c-1} C(T, r))^{-1} exp(e^{-25z²}(T - c + 1)/30)`. -/
theorem lemma_48 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (hpq : MatchingMarginals (T - c) p q)
    (hne : p ≠ q) (n : ℕ) (F : FTree T Bool) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hp : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw p) (fun a => !a))
    (hq : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw q) (fun a => a)) :
    2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
        Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) ≤ n := by sorry

end SqueezeSense
