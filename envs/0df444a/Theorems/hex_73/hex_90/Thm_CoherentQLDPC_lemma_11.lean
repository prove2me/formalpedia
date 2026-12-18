-- Prove2me | Theorems.hex_73.hex_90.Thm_CoherentQLDPC_lemma_11
-- name    : CoherentQLDPC.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:58.564334+00:00
-- url     : https://prove2.me/theorems/7390c813-1179-5c96-88c4-96c19c7bf2f3
-- title:
--   Lemma 11 — cluster resummation formula for $T_W'(t)$
-- statement:
--   Let $U$ be a local coherent error with locations $\Lambda$ and interaction graph $H$, let $m\ge1$, and for $W\subseteq\Lambda$ let $T_W(t)=\sum_{B\subseteq W}t^{\nu_m(B)}F_B$, where $\nu_m(B)$ counts the components of $H[B]$ with at least $m$ locations; $N_W[C]$ is the closed neighbourhood of $C$ in $H[W]$.
--
--   **Lemma 11.** For every $W\subseteq\Lambda$ and $0\le t\le1$,
--   $$T_W'(t)=\sum_{C\subseteq W:\ H[C]\text{ connected},\ |C|\ge m}F_C\circ T_{W\setminus N_W[C]}(t).$$
--
--   Differentiation isolates one large cluster and resums all configurations disconnected from it into another interpolation; this is what avoids a factor exponential in the circuit size.
--
--   **Formalization Note** $T_W(t)$ is a polynomial in $t$ with map coefficients; its derivative is taken entrywise, for every input operator.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: m = ⌈d/r⌉ and Γ the check connectivity graph → any integer m ≥ 1 and any graph Γ on the qubits; reason: the proof uses neither d nor the structure of Γ
--   - encoding: derivative of the map-valued function T_W → derivative of every matrix entry of T_W(t)(X), for every X; reason: finite-dimensional, equivalent
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 11, eq. (B44), p. 12

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix Classical
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 11 (cluster resummation)**, arXiv:2609.20537v1, p. 12. For every `W ⊆ Λ` and
`0 ≤ t ≤ 1`, `T_W'(t) = Σ_{C ⊆ W, H[C] connected, |C| ≥ m} F_C ∘ T_{W ∖ N_W[C]}(t)` (B44), the
derivative taken entrywise for every input operator. -/
theorem lemma_11 {n D r : ℕ} (Γ : SimpleGraph (Fin n)) (c : Circuit n D r) (η : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (W : Finset (Loc c.size)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (X : QOp n) (x y : Qb n) :
    HasDerivAt (fun τ : ℝ => c.TW Γ η m W τ X x y)
      ((∑ K ∈ W.powerset.filter
          (fun K => IsConnectedSet (c.interactionGraph Γ) K ∧ m ≤ K.card),
          c.FB η K ∘ c.TW Γ η m (W \ c.closedNbhd Γ W K) t) X x y) t := by sorry

end CoherentQLDPC
