-- Prove2me | Theorems.hex_c0.hex_9f.Thm_FixedMachinePrec_triggered_separator_endpoint
-- name    : FixedMachinePrec.triggered_separator_endpoint
-- status  : Proved
-- author  : @kj
-- created : 2026-12-04T12:25:53.146861+00:00
-- url     : https://prove2.me/theorems/c09f9dff-6474-5891-aeca-ed9f3ea81e84
-- title:
--   Triggered common endpoint with a causal promoted-job witness
-- statement:
--   For consecutive priority prefixes in a normalized full schedule, starting at an actual or exterior separator, there is a common endpoint for both prefixes. A strict move has a spare endpoint job with no old-high predecessor. It also has a causal witness: the newly promoted job lies after the starting position, at or before the endpoint, and outside the starting successor set (or exterior upset). This strengthens the common-endpoint interface used by recursive past-boundary inheritance. It asserts existence of an endpoint with that witness, not identification with every prescribed earliest-exception walk.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem. Strengthened auxiliary interface for the common-cutoff walk and the past-boundary invariant.

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem triggered_separator_endpoint {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (U : Finset (Fin N))
    (pri : List (Fin N)) (hl : IsPriorityList p U pri) (S : List (Finset (Fin N))) (norm : IsNormalized p m U pri S)
    (k s : ℕ) (hk : k < U.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) :
    let sep := fun L r => if r = 0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e) ∧
      (s < t → ∃ j ∈ priorityPrefix pri (k+1) \ priorityPrefix pri k,
        s < localTime S j ∧ localTime S j ≤ t ∧
        j ∉ (if s=0 then ext else succCone p (S.getD (s-1) ∅))) := by sorry

end FixedMachinePrec
