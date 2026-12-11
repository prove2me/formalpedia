-- Prove2me | Theorems.hex_4e.hex_69.Thm_CoherentQLDPC_lemma_7
-- name    : CoherentQLDPC.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:49.766995+00:00
-- url     : https://prove2.me/theorems/4e69db86-af9b-5f7b-9d6f-f9b5dcd7b1c8
-- title:
--   Lemma 7 — size, degree and component structure of the interaction graph
-- statement:
--   Let the code have generators of weight at most $w$ with every qubit in at most $\ell$ generator supports, $\kappa=\ell(w-1)$, and let $U$ be a local coherent error of depth $D$ and support bound $r$ on its $n$ qubits, with locations $\Lambda$, supports $S_\alpha$ and interaction graph $H$ built from the check graph $\Gamma$.
--
--   **Lemma 7.**
--
--   1. $|\Lambda|\le Dn$.
--   2. Every location has at most $D(\kappa+1)r-1$ neighbours in $H$.
--   3. If $C\subseteq\Lambda$ is connected in $H$, then $|S_C|\le r|C|$.
--   4. For every $B\subseteq\Lambda$ and every connected component $T$ of $\Gamma[S_B]$ there is a connected component $C$ of $H[B]$ with
--   $$T\subseteq S_C,\qquad |T|\le|S_C|\le r|C|.$$
--
--   These estimates convert components of locations into components of qubits and supply the degree bound used in cluster counting.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: w, ℓ, D, r positive integers → no positivity required; reason: with D = 0 or r = 0 there are no locations
--   - encoding: maximum degree of H → number of neighbours of each location; reason: same quantity
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 7, p. 10

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix Classical
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 7**, arXiv:2609.20537v1, p. 10. For a code whose generators have weight `≤ w` and
whose qubits lie in `≤ ℓ` generator supports (`κ = ℓ(w − 1)`), and a local coherent error of depth
`D` and support bound `r` on its `n` qubits, with interaction graph `H` built from the check graph
`Γ`: (1) `|Λ| ≤ Dn`; (2) every location has at most `D(κ + 1)r − 1` neighbours in `H`; (3) if
`C ⊆ Λ` is connected in `H` then `|S_C| ≤ r|C|`; (4) for every `B ⊆ Λ` and every connected
component `T` of `Γ[S_B]` there is a connected component `C` of `H[B]` with `T ⊆ S_C` and
`|T| ≤ |S_C| ≤ r|C|`. -/
theorem lemma_7 {n D r w ℓ : ℕ} (C : StabilizerCode n) (hLDPC : C.IsLDPC w ℓ)
    (c : Circuit n D r) :
    Fintype.card (Loc c.size) ≤ D * n ∧
      (∀ α : Loc c.size,
        (Finset.univ.filter fun β => (c.interactionGraph C.checkGraph).Adj α β).card ≤
          D * (ℓ * (w - 1) + 1) * r - 1) ∧
      (∀ K : Finset (Loc c.size), IsConnectedSet (c.interactionGraph C.checkGraph) K →
        (c.suppSet K).card ≤ r * K.card) ∧
      (∀ (B : Finset (Loc c.size)) (T : Finset (Fin n)),
        IsComponentOf C.checkGraph (c.suppSet B) T →
          ∃ K, IsComponentOf (c.interactionGraph C.checkGraph) B K ∧ T ⊆ c.suppSet K ∧
            T.card ≤ (c.suppSet K).card ∧ (c.suppSet K).card ≤ r * K.card) := by sorry

end CoherentQLDPC
