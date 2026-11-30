-- Prove2me | Theorems.hex_93.hex_b6.Thm_UpperTheory_Gal_crystallineComparison_matchStep_of
-- name    : UpperTheory.Gal.crystallineComparison.matchStep_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:17.182553+00:00
-- url     : https://prove2.me/theorems/93b6c31a-897f-503f-aa1b-423bda04ed02
-- title:
--   crystalline Comparison: match Step of
-- statement:
--   The crystalline Comparison construction uses the match Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PMatchStep.lean#L19-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PMatchStep.lean#L19-L79

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_9b.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PMatchStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.matchStep_of :
    GaussLin → SameNormBasic → LinFactor → MatchStep := by sorry
