-- Prove2me | Theorems.hex_b7.hex_a1.Thm_UnambiguousHierCore_unambiguous_closure
-- name    : UnambiguousHierCore.unambiguous_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:03:40.936064+00:00
-- url     : https://prove2.me/theorems/b7a1348c-7e0f-5043-93a1-6e8648057b35
-- title:
--   Unambiguous closure: Theorem 1 (Universal Unambiguous-Witness Product & Composition Closure):
-- statement:
--   Theorem 1 (Universal Unambiguous-Witness Product & Composition Closure):
--       (a) If P : X -> W1 -> Prop and Q : X -> W2 -> Prop are both unambiguous,
--           their conjunction witness (w1, w2) is unambiguous;
--       (b) If P : X -> W1 -> Prop is unambiguous and R : X -> W1 -> W2 -> Prop is unambiguous
--           for each fixed (x, w1), then the sequential paired witness (w1, w2) is unambiguous!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnambiguousHierCore.unambiguous_closure` from `lean/UnambiguousHierCore.lean` (`ARR-2026-68VR3XCP679YZVAR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Eliminatio", AIRR.SCIENCE record ARR-2026-68VR3XCP679YZVAR, https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/ (DOI: 10.5281/zenodo.24646501) â€” lean/UnambiguousHierCore.lean#L15-L36

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem UnambiguousHierCore.unambiguous_closure {X W1 W2 : Type}
    (P : X → W1 → Prop) (Q : X → W2 → Prop) (R : X → W1 → W2 → Prop)
    (hP : IsUnambiguous P) (hQ : IsUnambiguous Q)
    (hR : ∀ x w1, IsUnambiguous (fun (_ : Unit) w2 => R x w1 w2)) :
    IsUnambiguous (fun x (p : W1 × W2) => P x p.1 ∧ Q x p.2) ∧
    IsUnambiguous (fun x (p : W1 × W2) => P x p.1 ∧ R x p.1 p.2) := by sorry
