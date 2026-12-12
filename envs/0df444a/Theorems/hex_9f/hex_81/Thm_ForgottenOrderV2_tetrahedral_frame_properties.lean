-- Prove2me | Theorems.hex_9f.hex_81.Thm_ForgottenOrderV2_tetrahedral_frame_properties
-- name    : ForgottenOrderV2.tetrahedral_frame_properties
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:40.877082+00:00
-- url     : https://prove2.me/theorems/9f811557-b086-54e1-994e-641ef3774355
-- title:
--   Tetrahedral frame properties: The tetrahedral vectors are balanced, have squared norm 3, dot product -1, and `M = 4 I_3`
-- statement:
--   The tetrahedral vectors are balanced, have squared norm 3, dot product -1, and `M = 4 I_3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.tetrahedral_frame_properties` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L327-L336

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.tetrahedral_frame_properties :
    addVec (addVec (tetVec 0) (tetVec 1)) (addVec (tetVec 2) (tetVec 3)) = ⟨0, 0, 0⟩ ∧
    dot (tetVec 0) (tetVec 0) = 3 ∧
    dot (tetVec 0) (tetVec 1) = -1 ∧
    (∀ r c : Fin 3,
      outerEntry (tetVec 0) (tetVec 0) r c + outerEntry (tetVec 1) (tetVec 1) r c +
      outerEntry (tetVec 2) (tetVec 2) r c + outerEntry (tetVec 3) (tetVec 3) r c =
      if r = c then 4 else 0) := by sorry
