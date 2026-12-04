-- Prove2me | Theorems.hex_a7.hex_9d.Thm_GroundTheory_Global_isPrimitiveRoot_map_of_natCast_ne_zero
-- name    : GroundTheory.Global.isPrimitiveRoot_map_of_natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:55.966774+00:00
-- url     : https://prove2.me/theorems/a79d4da7-17f5-5b93-a736-6f528cf48cf4
-- title:
--   Global: is Primitive Root map of nat Cast ne zero
-- statement:
--   The Global construction uses the is Primitive Root map of nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L13-L20

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open Polynomial NumberField IsDedekindDomain IsLocalRing
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)

theorem GroundTheory.Global.isPrimitiveRoot_map_of_natCast_ne_zero {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : (n : S) ≠ 0) : IsPrimitiveRoot (f ζ) n := by sorry
