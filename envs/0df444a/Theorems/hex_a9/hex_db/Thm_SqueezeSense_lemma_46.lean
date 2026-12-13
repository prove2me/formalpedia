-- Prove2me | Theorems.hex_a9.hex_db.Thm_SqueezeSense_lemma_46
-- name    : SqueezeSense.lemma_46
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:15.269649+00:00
-- url     : https://prove2.me/theorems/a9dbddfd-3115-554a-acfc-218a6dcd6c18
-- title:
--   Lemma 46 — Walsh coefficient bound $e^{-\gamma_z|\sigma|}$ at every internal node
-- statement:
--   For every internal node $u$ of the $T$-time tree and every $\sigma\in\{0,1\}^{\tau(u)}$,
--   $$\big\|A^{(u)}_\sigma\big\|_1\le\exp(-\gamma_z|\sigma|),\qquad\gamma_z=\frac{e^{-25z^2}}{30}.$$
--   The internal nodes are those with an attached unit-time tree, those with a Gaussian experiment over $\tau(u)\ge2$ bins, and (in this formalization) coin nodes ($\tau=0$).
--
--   Differences from the source:
--   - encoding: a node u of a T-time tree with τ(u) = 1 and its attached unit-time tree 𝒰_u → an arbitrary unit-time tree valid on [0, 1]; reason: the attached tree is a unit-time tree on [t, t+1]; validity and leaf densities are invariant under the time shift, so the two classes coincide
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, d ∈ ℝ^t with a_j² + d_j² ≤ 1 (the data of such a node) and the amplitude-averaged local laws (H107) they define; reason: the local quantities of such a node depend only on (t, a, d)
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 46, p. 93

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 46: for every internal node `u` of the `T`-time tree and every `σ ∈ {0,1}^{τ(u)}`,
`‖A_σ^{(u)}‖₁ ≤ exp(-γ_z |σ|)` with `γ_z = e^{-25z²}/30`: (i) nodes with `τ(u) = 1` (attached
unit-time tree), (ii) nodes with `τ(u) = t ≥ 2`, and (iii) coin nodes (`τ = 0`). -/
theorem lemma_46 (z : ℝ) (hz : 1 ≤ z) :
    (∀ U : UTree, U.Valid 1 1 0 → ∀ σ : Fin 1 → Bool,
      uInt (fun ys => ENNReal.ofReal |walsh (pHTUnit (vz z) U) σ ys|) ≤
        ENNReal.ofReal (Real.exp (-gammaZ z * hw σ))) ∧
    (∀ (t : ℕ), 2 ≤ t → ∀ a d : Fin t → ℝ, (∀ j, a j ^ 2 + d j ^ 2 ≤ 1) → ∀ σ : Fin t → Bool,
      eLpNorm (walsh (pHT (vz z) a d) σ) 1 volume ≤
        ENNReal.ofReal (Real.exp (-gammaZ z * hw σ))) ∧
    intE2 (fun y => ENNReal.ofReal (coinDens y)) ≤ ENNReal.ofReal (Real.exp (-gammaZ z * 0)) := by sorry

end SqueezeSense
