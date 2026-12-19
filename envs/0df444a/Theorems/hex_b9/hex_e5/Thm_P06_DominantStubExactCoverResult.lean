-- Prove2me | Theorems.hex_b9.hex_e5.Thm_P06_DominantStubExactCoverResult
-- name    : P06_DominantStubExactCoverResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:54:12.206487+00:00
-- url     : https://prove2.me/theorems/b9e57cdb-5f7a-56f9-88bf-bc04fb9feb0f
-- title:
--   Dominant-capacity indexed stub schedule with exact event coverage
-- statement:
--   For any finite deficit profile and designated index a, if the sum of all other deficits is at most profile[a], there exists an injective assignment f from every indexed old occurrence outside a to a distinct local slot of a. The resulting equivalence explicitly maps each non-dominant stub to the false endpoint of its pair; each matched dominant slot to the true endpoint of its unique source; and precisely the unmatched dominant slots to singleton events. The statement is about indexed occurrences and event types only. It does not construct position lists, establish flattened formula owner counts, or prove a full exact-four formula completion.
-- source:
--   Standalone finite-combinatorial dominant branch, proving existence from the profile capacity condition and exact event semantics.

import Definitions.hex_10.hex_86.Def_P06_DominantStubExactCoverModel

theorem P06_DominantStubExactCoverResult
    (profile : List Nat) (a : Fin profile.length)
    (hCapacity : profile.sum - profile.get a ≤ profile.get a) :
    ∃ f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin (profile.get a),
      ∃ hf : Function.Injective f,
        DominantProfileScheduleSpec profile a f hf := by sorry
