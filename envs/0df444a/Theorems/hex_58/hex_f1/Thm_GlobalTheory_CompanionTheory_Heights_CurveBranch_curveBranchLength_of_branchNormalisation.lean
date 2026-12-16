-- Prove2me | Theorems.hex_58.hex_f1.Thm_GlobalTheory_CompanionTheory_Heights_CurveBranch_curveBranchLength_of_branchNormalisation
-- name    : GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength_of_branchNormalisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:46:01.131821+00:00
-- url     : https://prove2.me/theorems/58f1149b-4b60-53d1-9897-04eb33ccf52a
-- title:
--   Curve Branch: curve Branch Length of branch Normalisation
-- statement:
--   The Curve Branch construction uses the curve Branch Length of branch Normalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CurveBranchLengthHolds.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CurveBranchLengthHolds.lean#L9-L12

import Mathlib
import Definitions.hex_10.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveBranchLength
import Definitions.hex_3a.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_BranchInverseOffHypersurfaceHolds
import Definitions.hex_f1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BranchNormalisationHoldsStatement
import Definitions.hex_aa.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CurveBranchLengthHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Heights GlobalTheory.CompanionTheory.Heights.CurveBranch

theorem GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength_of_branchNormalisation
    (hB : GroundTheory.Heights₂.Heights.BranchNormalisation.Statement) :
    GroundTheory.Heights₂.Heights.CurveBranchLength.Statement := by sorry
