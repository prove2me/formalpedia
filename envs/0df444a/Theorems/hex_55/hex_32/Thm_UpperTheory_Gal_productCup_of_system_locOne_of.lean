-- Prove2me | Theorems.hex_55.hex_32.Thm_UpperTheory_Gal_productCup_of_system_locOne_of
-- name    : UpperTheory.Gal.productCup_of_system.locOne_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:07:24.093927+00:00
-- url     : https://prove2.me/theorems/55321c02-7da0-5984-8a41-d43f90c5ae61
-- title:
--   product Cup of system: loc One of
-- statement:
--   The product Cup of system construction uses the loc One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocOne.lean#L83-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocOne.lean#L83-L115

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.locOne_of :
    LocMax → ValBasic → LocOne := by sorry
