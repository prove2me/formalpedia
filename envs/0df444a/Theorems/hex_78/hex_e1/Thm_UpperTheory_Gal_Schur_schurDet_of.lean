-- Prove2me | Theorems.hex_78.hex_e1.Thm_UpperTheory_Gal_Schur_schurDet_of
-- name    : UpperTheory.Gal.Schur.schurDet_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:52.096537+00:00
-- url     : https://prove2.me/theorems/78e18a3b-22c4-5541-af86-e8f09eafe6e4
-- title:
--   Schur: schur Det of
-- statement:
--   The Schur construction uses the schur Det of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurDetOf.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurDetOf.lean#L53-L59

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_8d.hex_41.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurDetOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.schurDet_of :
    Comparison₂ → SchurDet := by sorry
