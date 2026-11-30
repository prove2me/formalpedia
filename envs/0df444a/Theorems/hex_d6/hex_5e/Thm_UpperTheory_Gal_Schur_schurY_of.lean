-- Prove2me | Theorems.hex_d6.hex_5e.Thm_UpperTheory_Gal_Schur_schurY_of
-- name    : UpperTheory.Gal.Schur.schurY_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:57.31452+00:00
-- url     : https://prove2.me/theorems/d65e6fbd-c918-5cc6-9bc6-ba1c58f1e3b7
-- title:
--   Schur: schur Y of
-- statement:
--   The Schur construction uses the schur Y of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYOf.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYOf.lean#L6-L43

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_45.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.schurY_of :
    SchurYClr → VdmSplit → SchurY := by sorry
