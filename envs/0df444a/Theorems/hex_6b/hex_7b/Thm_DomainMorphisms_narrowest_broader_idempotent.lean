-- Prove2me | Theorems.hex_6b.hex_7b.Thm_DomainMorphisms_narrowest_broader_idempotent
-- name    : DomainMorphisms.narrowest_broader_idempotent
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:10:33.427879+00:00
-- url     : https://prove2.me/theorems/6b7bb4b6-b08e-5494-98a7-04e131025899
-- title:
--   Step — on the whole context the map is a projection
-- statement:
--   The problem's projection claim: when source and codomain coincide (the whole context), a narrowest-broader map is idempotent on the domain. A sub-target of the structure-preservation conjecture.
-- source:
--   https://assumptionsofphysics.org/problems/013-DomainMorphisms

import Mathlib
import Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs

namespace DomainMorphisms
variable (S : Type) [CompleteBooleanAlgebra S]
theorem narrowest_broader_idempotent (D : ExperimentalDomain S) (m : S → S)
    (hm : NarrowestBroader S D D m) :
    ∀ s ∈ D.carrier, m (m s) = m s := by sorry
end DomainMorphisms
