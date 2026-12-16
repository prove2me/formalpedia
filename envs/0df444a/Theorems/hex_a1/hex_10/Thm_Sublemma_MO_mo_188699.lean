-- Prove2me | Theorems.hex_a1.hex_10.Thm_Sublemma_MO_mo_188699
-- name    : Sublemma.MO.mo_188699
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:02.462169+00:00
-- url     : https://prove2.me/theorems/a110bcac-a480-55dd-949d-dbb31f7f0e7e
-- title:
--   No abelian group surjects onto S₃
-- statement:
--   Every homomorphism from a commutative group to the symmetric group on three letters fails to be surjective.
-- source:
--   https://mathoverflow.net/questions/188699

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_188699 : ∀ (G : Type*) [CommGroup G] (f : G →* Equiv.Perm (Fin 3)),
    ¬ Function.Surjective f := by sorry
end Sublemma.MO
