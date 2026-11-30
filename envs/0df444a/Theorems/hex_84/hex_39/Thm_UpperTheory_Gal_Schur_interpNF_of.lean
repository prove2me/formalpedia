-- Prove2me | Theorems.hex_84.hex_39.Thm_UpperTheory_Gal_Schur_interpNF_of
-- name    : UpperTheory.Gal.Schur.interpNF_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:42.679432+00:00
-- url     : https://prove2.me/theorems/84395937-85ba-5310-a07a-2d46c67ecfff
-- title:
--   Schur: interp NF of
-- statement:
--   The Schur construction uses the interp NF of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PInterpNF.lean#L31-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PInterpNF.lean#L31-L81

import Mathlib
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClr
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_ce.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PInterpNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.interpNF_of : Interp → InterpNF := by sorry
