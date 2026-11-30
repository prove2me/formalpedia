-- Prove2me | Theorems.hex_81.hex_dd.Thm_UpperTheory_Gal_crystallineComparison_splitsBC_of
-- name    : UpperTheory.Gal.crystallineComparison.splitsBC_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:03.087334+00:00
-- url     : https://prove2.me/theorems/81dd329d-288b-4fb3-a5e4-d01382b54816
-- title:
--   crystalline Comparison: splits BC of
-- statement:
--   The crystalline Comparison construction uses the splits BC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSplitsBC.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSplitsBC.lean#L6-L36

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_0e.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSplitsBC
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

theorem UpperTheory.Gal.crystallineComparison.splitsBC_of :
    SplitsBC := by sorry
