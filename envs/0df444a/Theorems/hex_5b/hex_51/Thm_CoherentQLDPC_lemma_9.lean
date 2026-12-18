-- Prove2me | Theorems.hex_5b.hex_51.Thm_CoherentQLDPC_lemma_9
-- name    : CoherentQLDPC.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:58.130766+00:00
-- url     : https://prove2.me/theorems/5b514490-f1e5-5a27-8aab-26e383603351
-- title:
--   Lemma 9 — small-cluster part of the error expansion leaks no logical information
-- statement:
--   Let $d$ be at most the code distance, $U$ a local coherent error with support bound $r\ge1$, $m=\lceil d/r\rceil$, and
--   $$T_{\rm small}=\sum_{B\subseteq\Lambda:\ \text{every component of }H[B]\text{ has }<m\text{ locations}}F_B .$$
--
--   **Lemma 9.** There is a diagonal operator $\sigma_{\rm small}$ on the syndrome register such that
--   $$Q_{\rm syn}\circ T_{\rm small}\circ\mathrm{Ad}_V(X)=\mathrm{Tr}(X)\,\sigma_{\rm small}\qquad\text{for every }X,$$
--   and consequently
--   $$Q_{\rm syn}\circ T_{\rm small}\circ\mathrm{Ad}_V\circ(\mathrm{id}-D_A)=0.$$
--
--   So only error configurations containing a cluster of at least $m$ locations contribute to the leakage bounded in Lemma 6.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: d is the code distance → any d such that every Pauli of weight < d with trivial syndrome acts on the code space as a scalar; reason: the true distance satisfies this
--   - encoding: a diagonal operator σ_small → diag(σ) for a function σ on the valid syndromes; reason: same operators
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 9, eqs. (B29)–(B30), p. 11

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 9**, arXiv:2609.20537v1, p. 11. With `m = ⌈d/r⌉` and `T_small` the sum of the `F_B`
whose `H[B]`-components all have fewer than `m` locations, there is a diagonal operator
`σ_small` on the syndrome register with `Q_syn ∘ T_small ∘ Ad_V (X) = Tr(X) σ_small` for every `X`
(B29); consequently `Q_syn ∘ T_small ∘ Ad_V ∘ (id − D_A) = 0` (B30). -/
theorem lemma_9 {n D r d : ℕ} (C : StabilizerCode n) (hC : C.IsValid) (hd : C.DistanceAtLeast d)
    (hr : 1 ≤ r) (c : Circuit n D r) (η : ℝ) :
    (∃ σ : C.Syn → ℂ, ∀ X : Matrix (Lq C.k) (Lq C.k) ℂ,
        (C.synChannel ∘ c.Tsmall C.checkGraph η ⌈(d : ℝ) / r⌉₊ ∘ C.encode) X =
          X.trace • Matrix.diagonal σ) ∧
      C.synChannel ∘ c.Tsmall C.checkGraph η ⌈(d : ℝ) / r⌉₊ ∘ C.encode ∘
          (id - depol (Lq C.k)) = 0 := by sorry

end CoherentQLDPC
