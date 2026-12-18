-- Prove2me | Theorems.hex_70.hex_e5.Thm_ChoresWMMS_lemma_1
-- name    : ChoresWMMS.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:05.723149+00:00
-- url     : https://prove2.me/theorems/70e55540-6b51-509a-a096-08cc415a4fd5
-- title:
--   Lemma 1 — the delegating agents' life windows cover all items
-- statement:
--   On a canonical instance, for every run of Algorithm 1 and every choice of last-to-exit agents, every item lies in the life window $\Phi_r$ of some delegating group $r\in N^*$, i.e. $\bigcup_{a_i\in N^*}\Phi_i=[1,m]$.
--
--   Differences from the source:
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
--   - reading: a_i is 'the' agent of G_i who becomes inactive last; d_i = argmax_h {v_i(e_h) > w_i}; f_i the round a_i becomes inactive → any choice del of a last-to-exit agent per group (IsLastToExit); d_i = 0 if no item costs a_i more than w_i; f_i = m if a_i never becomes inactive; reason: ties among agents are not resolved by the paper, so every choice is covered; d_i = 0 is consistent with d_i ≤ L_i and L_1 = 0; the paper is silent on agents that never exit, and m keeps Φ_i inside [1, m]
-- source:
--   arXiv:2510.06581v2, Lemma 1, p. 10 (proof pp. 10-15)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Lemma 1 (arXiv:2510.06581v2, p. 10): the life windows of the delegating agents cover all
items, `⋃_{a_i ∈ N*} Φ_i = [1, m]`. -/
theorem lemma_1 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del) (e : Fin m) :
    ∃ r ∈ delegatingGroups (lastExpensive I del) (exitOfGroup I own del) (numGroups I),
      e ∈ lifeWindow I own del r := by sorry

end ChoresWMMS
