-- Prove2me | Theorems.hex_db.hex_47.Thm_MatchIndiff_PublicSM_lemma_D_17_nonempty
-- name    : MatchIndiff.PublicSM.lemma_D_17_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T04:58:00.902478+00:00
-- url     : https://prove2.me/theorems/db47ab20-55b4-5ff5-979d-29484bb5fa0a
-- title:
--   Lemma D.17 (at least one student) — an accepted mask and comparison tape replay the true execution; m_Q + 2|E| bits suffice
-- statement:
--   Fix a market with at least one student, public priorities $Q$, a deterministic public procedure that makes comparison requests, and the actual student rows $P$; let $E$ be the set of mutually acceptable pairs. If all students accept the row bits and a comparison tape, then the published mask is exactly $E$ and the public execution is the execution on the actual mutual pairs and actual student comparisons: every recorded answer is the named student's true answer and the procedure stops exactly at the end of the tape. Consequently, if the procedure makes at most $|E|$ comparison requests on the actual data, it has a student-local transcript certificate of at most
--   $$m_Q+2|E|$$
--   bits (one bit per public pair position and two per request), apart from its public initial data.
--
--   Algorithms 15 and 16, at any fixed choice rules, are such procedures; this is how Theorem D.8 records only answers, not request identities.
--
--   Differences from the source:
--   - addition: the hypothesis $n\ge 1$ (at least one student); reason: the lemma as printed has no such hypothesis, and with no student "all students accept" holds for every board, including boards with an unused bit, on which the public replay fails (counterexample $n=m=0$, board $=[1]$, found by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee; the statement without the hypothesis is Disproved on the platform). With one student the proof of the lemma goes through: that student's check replays the whole tape
--   - reading: its public execution is the execution on the actual mutual pairs and actual student comparisons → the mask decodes to the actual mutual graph trueE, and replaying the tape on it yields an answer list that IsTrueRun (every answer true for its request, the procedure stops after the last one); reason: the formal content of executing on actual data
--   - reading: a procedure (with public initial data) → any Procedure: a function of the mutual-pair graph and the previous answers to the next request or stop; public initial data are part of the function; reason: covers Algorithms 15 and 16 at every fixed choice rule, as the lemma intends
--   - encoding: row bits in fixed school and student identifier order, two-bit answers with the fourth code forbidden, certificate length in bits → board : List Bool = mask in pubPairs order followed by the tape; codes 00/01/10, 11 rejected; length board.length; reason: Lean convention
--   - encoding: students N, schools H, weak rows, ⊥ with rank m + 1 → Fin n, Fin m, rows r : Fin k → ℕ with IsRow (0 = unacceptable, j = j-th tie class), rk with ⊥ ↦ k + 1 and unacceptable ↦ k + 2, matchings with Option values; reason: Lean convention; the gap-free row encoding is a bijection with the paper's rows and rk orders partners exactly as the paper does
-- source:
--   Zhang, Zhao, Xu, Xi, Zhao, Structural Complexity of Matching with Indifferences, STOC 2027 submission (manuscript sha256 22dfb437…), p. 99, Lemma D.17

import Mathlib
import Definitions.hex_2c.hex_4f.Def_MatchIndiff_PublicSM_Model
import Definitions.hex_38.hex_b0.Def_MatchIndiff_PublicSM_Tape

namespace MatchIndiff.PublicSM

/-- Lemma D.17 (p. 99) for a market with at least one student: if all students accept the row bits
and a comparison tape, the mask is the actual mutual-pair graph and the public execution is the
execution on the actual mutual pairs and actual student comparisons; a procedure making at most
`|E|` comparison requests has a student-local transcript certificate of at most `m_Q + 2|E|` bits.
Without a student the hypothesis "all students accept" is empty and the first assertion fails
(board `[true]`, `n = m = 0`). -/
theorem lemma_D_17_nonempty {n m : ℕ} (hn : 0 < n) (Q : Fin m → Fin n → ℕ) (P : Fin n → Fin m → ℕ)
    (hQ : ∀ h, IsRow (Q h)) (hP : ∀ i, IsRow (P i)) (proc : Procedure n m) :
    (∀ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) →
      maskE Q (board.take (pubPairs Q).length) = trueE Q P ∧
        ∃ ans, replay (proc (trueE Q P)) [] (board.drop (pubPairs Q).length) = some ans ∧
          IsTrueRun proc (trueE Q P) P ans) ∧
    (∀ ans : List Ans, IsTrueRun proc (trueE Q P) P ans →
      ans.length ≤ (Finset.univ.filter (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card →
      ∃ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) ∧
        board.length ≤ mQ Q + 2 * (Finset.univ.filter
          (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card) := by sorry

end MatchIndiff.PublicSM
