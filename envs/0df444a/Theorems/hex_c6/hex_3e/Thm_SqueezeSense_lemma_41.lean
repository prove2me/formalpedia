-- Prove2me | Theorems.hex_c6.hex_3e.Thm_SqueezeSense_lemma_41
-- name    : SqueezeSense.lemma_41
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:36.428128+00:00
-- url     : https://prove2.me/theorems/c63ec5d0-5011-507f-bbff-b66d2b814f01
-- title:
--   Lemma 41 — Walsh coefficients of a unit-time tree (CV Hypothesis Testing)
-- statement:
--   Let $u$ be a node of a $T$-time tree with $\tau(u)=1$ and attached unit-time tree $\mathcal U_u$, with local laws $p^{(u)}_\xi$ = the leaf law of $\mathcal U_u$ for bin value $(-1)^\xi b$, averaged over $b\sim\mathrm{Unif}[1/2,3/2]$. For $\sigma\in\{0,1\}$ let $A^{(u)}_\sigma=\mathbb E_{\xi\in\{0,1\}}(-1)^{\xi\sigma}p^{(u)}_\xi$. Then for every $z\ge1$,
--   $$\big\|A^{(u)}_\sigma\big\|_1\le\exp\Big(-\tfrac16e^{-45z^2/2}\,|\sigma|\Big)\qquad\text{(H102)}.$$
--
--   Differences from the source:
--   - encoding: a node u of a T-time tree with τ(u) = 1 and its attached unit-time tree 𝒰_u → an arbitrary unit-time tree valid on [0, 1]; reason: the attached tree is a unit-time tree on [t, t+1]; validity and leaf densities are invariant under the time shift, so the two classes coincide
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 41, p. 87

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 41: for a node `u` with `τ(u) = 1` and attached unit-time tree `𝒰_u` (CV Hypothesis
Testing local laws: bin value `(-1)^ξ b`, `b ∼ Unif[1/2, 3/2]`), and `σ ∈ {0,1}`,
`‖A_σ^{(u)}‖₁ ≤ exp(-(1/6) e^{-45z²/2} |σ|)` (H102), for every `z ≥ 1`. -/
theorem lemma_41 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0) (σ : Fin 1 → Bool) :
    uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2) * hw σ)) := by sorry

end SqueezeSense
