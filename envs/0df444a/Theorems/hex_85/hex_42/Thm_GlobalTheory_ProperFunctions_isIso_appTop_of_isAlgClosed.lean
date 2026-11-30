-- Prove2me | Theorems.hex_85.hex_42.Thm_GlobalTheory_ProperFunctions_isIso_appTop_of_isAlgClosed
-- name    : GlobalTheory.ProperFunctions.isIso_appTop_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:56:30.462512+00:00
-- url     : https://prove2.me/theorems/85426428-2af2-47f4-9bef-1661490ca2ef
-- title:
--   Proper Functions: is Iso app Top of is Alg Closed
-- statement:
--   The Proper Functions construction uses the is Iso app Top of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsIsoAppTopOfIsPullbackOfSurjective.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsIsoAppTopOfIsPullbackOfSurjective.lean#L160-L170

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite
universe u
open GlobalTheory
open GlobalTheory.ProperFunctions
variable {X S : Scheme.{u}}

theorem GlobalTheory.ProperFunctions.isIso_appTop_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsIntegral X] [UniversallyClosed p] : IsIso p.appTop := by sorry
