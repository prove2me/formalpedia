-- Prove2me | Theorems.hex_96.hex_e6.Thm_DomainMorphisms_narrowest_broader_monotone
-- name    : DomainMorphisms.narrowest_broader_monotone
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:11:22.627106+00:00
-- url     : https://prove2.me/theorems/96e6876d-e1e8-5249-8228-66fa78b20aca
-- title:
--   Goal — narrowest-broader maps preserve narrowness
-- statement:
--   The testable conjecture of problem #013: any map with the narrowest-broader property (m(sX) is the narrowest DY-statement broader than sX) is monotone on the source domain — i.e. preservation of narrowness is a corollary of the single requirement. The narrowest-broader map is a hunch, not an established definition.
-- source:
--   https://assumptionsofphysics.org/problems/013-DomainMorphisms

import Mathlib
import Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs

namespace DomainMorphisms
variable (S : Type) [CompleteBooleanAlgebra S]
theorem narrowest_broader_monotone (DX DY : ExperimentalDomain S) (m : S → S)
    (hm : NarrowestBroader S DX DY m) :
    ∀ sX ∈ DX.carrier, ∀ sX' ∈ DX.carrier, sX ≤ sX' → m sX ≤ m sX' := by sorry
end DomainMorphisms
