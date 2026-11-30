-- Prove2me | Theorems.hex_c3.hex_3e.Thm_UpperTheory_Gal_Schur_schurYClr_of
-- name    : UpperTheory.Gal.Schur.schurYClr_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:06.562947+00:00
-- url     : https://prove2.me/theorems/c33e87ad-3aeb-534b-b2f1-1926d0058968
-- title:
--   Schur: schur YClr of
-- statement:
--   The Schur construction uses the schur YClr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYClrOf.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYClrOf.lean#L11-L45

import Mathlib
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClr
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_69.hex_00.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYClrOf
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

theorem UpperTheory.Gal.Schur.schurYClr_of : Comparison₂ → MixDet → SchurYClr ∧ SchurYOffClr := by sorry
