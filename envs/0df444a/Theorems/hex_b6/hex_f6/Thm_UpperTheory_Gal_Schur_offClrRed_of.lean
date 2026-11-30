-- Prove2me | Theorems.hex_b6.hex_f6.Thm_UpperTheory_Gal_Schur_offClrRed_of
-- name    : UpperTheory.Gal.Schur.offClrRed_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:16.577034+00:00
-- url     : https://prove2.me/theorems/b6f655cb-6aef-5670-8a33-13f4ca67286f
-- title:
--   Schur: off Clr Red of
-- statement:
--   The Schur construction uses the off Clr Red of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/POffRed.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/POffRed.lean#L10-L33

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_b6.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_POffRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.offClrRed_of :
    OffClrPow → OffClrRed := by sorry
