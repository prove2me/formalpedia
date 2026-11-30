-- Prove2me | Theorems.hex_7e.hex_83.Thm_UpperTheory_V_AlgebraTools_IsCplAt_existsUnique_lift
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.existsUnique_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:47.170072+00:00
-- url     : https://prove2.me/theorems/7e835c22-85e3-52aa-8543-c55463ce8189
-- title:
--   Is Cpl At: exists Unique lift
-- statement:
--   The Is Cpl At construction uses the exists Unique lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplLift.lean#L78-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplLift.lean#L78-L152

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
import Definitions.hex_2c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.existsUnique_lift :
    ∀ (R : Type) [CommRing R] (p : Ideal R) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B], IsCplAt R p B →
      ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C] (φ : R →+* C),
      (maximalIdeal C).comap φ = p → ∃! ψ : B →+* C, ψ.comp (algebraMap R B) = φ := by sorry
