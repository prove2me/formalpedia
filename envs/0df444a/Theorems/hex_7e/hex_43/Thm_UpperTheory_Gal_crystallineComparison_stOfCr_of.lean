-- Prove2me | Theorems.hex_7e.hex_43.Thm_UpperTheory_Gal_crystallineComparison_stOfCr_of
-- name    : UpperTheory.Gal.crystallineComparison.stOfCr_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:04.503261+00:00
-- url     : https://prove2.me/theorems/7e43b89c-8c12-56d4-a061-e279bfb8a749
-- title:
--   crystalline Comparison: st Of Cr of
-- statement:
--   The crystalline Comparison construction uses the st Of Cr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PStOfCr.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PStOfCr.lean#L30-L38

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstAtOfIsCrysAt
import Definitions.hex_06.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PStOfCr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.stOfCr_of :
    AnnPer → BoundSt → StOfCr := by sorry
