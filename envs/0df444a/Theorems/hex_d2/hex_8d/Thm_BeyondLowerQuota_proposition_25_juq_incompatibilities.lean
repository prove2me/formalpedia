-- Prove2me | Theorems.hex_d2.hex_8d.Thm_BeyondLowerQuota_proposition_25_juq_incompatibilities
-- name    : BeyondLowerQuota.proposition_25_juq_incompatibilities
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:58.070919+00:00
-- url     : https://prove2.me/theorems/d28dfbce-9960-5cb7-98b0-43d545d17d80
-- title:
--   Proposition 25 — JUQ is incompatible with FJR, perfect representation, and (exhaustively) priceability (corrected: nonempty cohesive groups)
-- statement:
--   (i) On some instance no committee ($|W|\le k$) satisfies both fully justified representation and JUQ. (ii) On some instance a committee satisfying perfect representation exists, but no committee ($|W|\le k$) satisfies both perfect representation and JUQ. (iii) On some instance no committee of size exactly $k$ is both priceable and JUQ.
--
--   Differences from the source:
--   - correction: weakly (ℓ, C′)-cohesive groups N′ ⊆ N, N′ possibly empty (Definition 12) → N′ nonempty; reason: read literally, N′ = ∅ is weakly (ℓ, ∅)-cohesive and FJR would require some i ∈ ∅, so no committee satisfies FJR and (i) would hold vacuously; groups are nonempty in Peters et al. (2021); with nonempty groups (i) holds on Table 7 (A1–A12 are weakly (3, {c1,…,c6})-cohesive)
--   - reading: "JUQ is incompatible with X" → on some instance no committee satisfies both X and JUQ (committees of size at most k; size exactly k for (iii)); for (ii) a perfect-representation committee also exists there; reason: the proof exhibits one instance per clause and notes in (ii) that a perfect-representation committee exists; exhaustiveness qualifies only (iii)
--   - encoding: an instance → an instance with voters Fin n and candidates Fin m; reason: every finite instance is a relabelling of one with candidates and voters numbered
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 25, printed p. 31 (PDF p. 32), proof PDF pp. 32–33

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
import Definitions.hex_be.hex_16.Def_BeyondLowerQuota_OtherAxioms

namespace BeyondLowerQuota

/-- **Proposition 25** (arXiv:2606.19968v1, Appendix B.3, printed p. 30, PDF p. 32). JUQ is
incompatible with (i) fully justified representation, (ii) perfect representation, and, if we
additionally require exhaustiveness, (iii) priceability:
(i) on some instance no committee (`|W| ≤ k`) satisfies both FJR and JUQ;
(ii) on some instance a committee satisfying perfect representation exists, but no committee
(`|W| ≤ k`) satisfies both perfect representation and JUQ;
(iii) on some instance no committee of size exactly `k` is both priceable and JUQ. -/
theorem proposition_25_juq_incompatibilities :
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      ∀ W : Finset (Fin m), W.card ≤ E.k → ¬ (E.FJR W ∧ E.JUQ W)) ∧
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      (∃ W : Finset (Fin m), W.card ≤ E.k ∧ E.PerfectRep W) ∧
        ∀ W : Finset (Fin m), W.card ≤ E.k → ¬ (E.PerfectRep W ∧ E.JUQ W)) ∧
    (∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      ∀ W : Finset (Fin m), W.card = E.k → ¬ (E.Priceable W ∧ E.JUQ W)) := by sorry

end BeyondLowerQuota
