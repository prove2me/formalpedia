-- Prove2me | Theorems.hex_af.hex_02.Thm_UpperTheory_Gal_productCup_of_system_fixZ_of
-- name    : UpperTheory.Gal.productCup_of_system.fixZ_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:06:57.545523+00:00
-- url     : https://prove2.me/theorems/af0241e0-aa35-5942-8bfc-ff03d4b98030
-- title:
--   product Cup of system: fix Z of
-- statement:
--   The product Cup of system construction uses the fix Z of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FixZOf.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FixZOf.lean#L6-L48

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_f4.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FixZOf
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

theorem UpperTheory.Gal.productCup_of_system.fixZ_of :
    ValBasic → RYBasic → FixZ := by sorry
