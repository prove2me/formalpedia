-- Prove2me | Theorems.hex_c5.hex_80.Thm_UpperTheory_Gal_productCup_of_system_dtPull_of
-- name    : UpperTheory.Gal.productCup_of_system.dtPull_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:07:25.311836+00:00
-- url     : https://prove2.me/theorems/c580406d-b2b8-52ab-8cff-c520931847a7
-- title:
--   product Cup of system: dt Pull of
-- statement:
--   The product Cup of system construction uses the dt Pull of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PDtPull.lean#L93-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PDtPull.lean#L93-L156

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_89.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtPull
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

theorem UpperTheory.Gal.productCup_of_system.dtPull_of :
    LocOne → ValBasic → DtPull := by sorry
