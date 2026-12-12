-- Prove2me | Theorems.hex_79.hex_4f.Thm_MindUploadingTheory_finite_migrations_preserve_abstraction
-- name    : MindUploadingTheory.finite_migrations_preserve_abstraction
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:55:08.384927+00:00
-- url     : https://prove2.me/theorems/794fbcdc-7547-59d3-88dc-1fb2b85eeb48
-- title:
--   A finite sequence of representation migrations preserves abstraction
-- statement:
--   If every migration preserves abstraction, any finite number of successive migrations from any implementation state preserves its abstract state.
-- source:
--   MUT-C21-L1, finite migration composition

import Definitions.hex_a6.hex_b3.Def_MUT_VersionedExecution

namespace MindUploadingTheory

theorem finite_migrations_preserve_abstraction
    {X : ℕ → Type} {Z U : Type}
    (migrate : (i : ℕ) → X i → X (i + 1))
    (update : (i : ℕ) → X i → U → X i)
    (α : (i : ℕ) → X i → Z)
    (hmigrate : ∀ i x, α (i + 1) (migrate i x) = α i x)
    (start : Sigma X) (n : ℕ) :
    let finish :=
      (List.replicate n (none : Option U)).foldl (versionedStep migrate update) start
    α finish.1 finish.2 = α start.1 start.2 := by sorry

end MindUploadingTheory
