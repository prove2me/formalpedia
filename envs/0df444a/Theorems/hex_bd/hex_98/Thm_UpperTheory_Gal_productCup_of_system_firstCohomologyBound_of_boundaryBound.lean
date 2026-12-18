-- Prove2me | Theorems.hex_bd.hex_98.Thm_UpperTheory_Gal_productCup_of_system_firstCohomologyBound_of_boundaryBound
-- name    : UpperTheory.Gal.productCup_of_system.firstCohomologyBound_of_boundaryBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:44:36.921661+00:00
-- url     : https://prove2.me/theorems/bd983e11-105f-5648-a8b7-3241f7bf1f6c
-- title:
--   product Cup of system: first Cohomology Bound of boundary Bound
-- statement:
--   The product Cup of system construction uses the first Cohomology Bound of boundary Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/EuclideanHeightMul.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/EuclideanHeightMul.lean#L169-L172

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_87.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_EuclideanHeightMul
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
set_option autoImplicit false

theorem UpperTheory.Gal.productCup_of_system.firstCohomologyBound_of_boundaryBound :
    KoszulExactBelowLengthOfWeaklyRegular → K1 := by sorry
