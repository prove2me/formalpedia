-- Prove2me | Theorems.hex_a7.hex_85.Thm_SqueezeSense_lemma_36
-- name    : SqueezeSense.lemma_36
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:54.052161+00:00
-- url     : https://prove2.me/theorems/a785c096-53d2-55c4-9fde-d3a001ca1006
-- title:
--   Lemma 36 — local factor bound at every internal node
-- statement:
--   For every internal node $u$ of the $T$-time tree,
--   $$\big\|f^{(u)}\big\|_1\le\exp\Big(-\frac{e^{-3z^2}\,\tau(u)}{90}\Big).$$
--   The internal nodes are those with an attached unit-time tree ($\tau(u)=1$), those with a Gaussian experiment over $\tau(u)\ge2$ bins, and (in this formalization) coin nodes, for which $\tau=0$ and $f$ is the coin density.
--
--   Differences from the source:
--   - encoding: a node u of a T-time tree with τ(u) = 1 and its attached unit-time tree 𝒰_u → an arbitrary unit-time tree valid on [0, 1]; reason: the attached tree is a unit-time tree on [t, t+1]; validity and leaf densities are invariant under the time shift, so the two classes coincide
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, b ∈ ℝ^t with a_j² + b_j² ≤ 1 (the data of such a node) and the local laws they define; reason: the local quantities of such a node depend only on (t, a, b)
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 36, p. 81

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 36: for every internal node `u` of a `T`-time tree, `‖f^{(u)}‖₁ ≤ exp(-e^{-3z²} τ(u)/90)`:
(i) nodes with `τ(u) = 1` (an attached unit-time tree), (ii) nodes with `τ(u) = t ≥ 2`, and
(iii) coin nodes (`τ = 0`, local factor the coin density). -/
theorem lemma_36 (z : ℝ) (hz : 1 ≤ z) :
    (∀ U : UTree, U.Valid 1 1 0 →
      uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 1 / 90))) ∧
    (∀ (t : ℕ), 2 ≤ t → ∀ a b : Fin t → ℝ, (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) →
      eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
        ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90))) ∧
    intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * 0 / 90)) := by sorry

end SqueezeSense
