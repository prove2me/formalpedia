-- Prove2me | Theorems.hex_ab.hex_c9.Thm_MindUploadTheory_preserved_record_suffices_iff
-- name    : MindUploadTheory.preserved_record_suffices_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:52.465082+00:00
-- url     : https://prove2.me/theorems/abc965f8-cbd5-522e-b485-a9d2e2b77d69
-- title:
--   A preserved record suffices iff it separates behaviourally different states
-- statement:
--   Let $(S,\delta,\lambda)$ be a deterministic system with input alphabet $I$, transition map $\delta : S\times I\to S$ and output map $\lambda : S \to O$, where $O$ is nonempty. Write $\delta^*(s,w)$ for the state reached after reading the word $w$. Let $\pi : S \to P$ assign to each state the record kept by a preservation method. There is a restoration map $R : P \times I^* \to O$ with
--
--   $$R(\pi(s), w) = \lambda(\delta^*(s,w)) \quad \text{for all states } s \text{ and words } w$$
--
--   if and only if, for all states $s, t$,
--
--   $$\pi(s) = \pi(t) \implies \lambda(\delta^*(s,w)) = \lambda(\delta^*(t,w)) \text{ for every word } w .$$
--
--   In the information pillar of the mind-upload.com program this says that a preservation method suffices for restoring all future behaviour exactly when no two behaviourally different states leave the same record.
--
--   **Formalization Note** Nonemptiness of $O$ is needed: otherwise a restoration map cannot be defined on records that no state produces.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T6, https://mind-upload.com/projects/theory/#formal-t6 .

import Mathlib.Logic.Basic

namespace MindUploadTheory
theorem preserved_record_suffices_iff {S P I O : Type*} [Nonempty O]
    (step : S → I → S) (out : S → O) (preserve : S → P) :
    (∃ restore : P → List I → O,
      ∀ (s : S) (w : List I), restore (preserve s) w = out (w.foldl step s)) ↔
    (∀ s t : S, preserve s = preserve t →
      ∀ w : List I, out (w.foldl step s) = out (w.foldl step t)) := by sorry
end MindUploadTheory
