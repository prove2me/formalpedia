-- Prove2me | Theorems.hex_70.hex_00.Thm_UpperTheory_Gal_Schur_offClrPow_of
-- name    : UpperTheory.Gal.Schur.offClrPow_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:46.369361+00:00
-- url     : https://prove2.me/theorems/7000bfb7-fe73-5523-98a5-04c6cfa0abb5
-- title:
--   Schur: off Clr Pow of
-- statement:
--   The Schur construction uses the off Clr Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/POffPow.lean#L6-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/POffPow.lean#L6-L46

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_22.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_POffPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.offClrPow_of :
    SchurYOffClr → VdmSplit → PairCount → OffClrPow := by sorry
