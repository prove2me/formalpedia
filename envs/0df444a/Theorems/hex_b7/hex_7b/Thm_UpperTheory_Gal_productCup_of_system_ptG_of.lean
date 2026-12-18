-- Prove2me | Theorems.hex_b7.hex_7b.Thm_UpperTheory_Gal_productCup_of_system_ptG_of
-- name    : UpperTheory.Gal.productCup_of_system.ptG_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:23.864798+00:00
-- url     : https://prove2.me/theorems/b77b150e-84e6-5b75-a528-91eaa072ad74
-- title:
--   product Cup of system: pt G of
-- statement:
--   The product Cup of system construction uses the pt G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IntegralClosureMonoSubset.lean#L235-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IntegralClosureMonoSubset.lean#L235-L285

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_92.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureMonoSubset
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

theorem UpperTheory.Gal.productCup_of_system.ptG_of :
    LocEq → ValBasic → RYBasic → PtT → PtG := by sorry
