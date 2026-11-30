-- Prove2me | Theorems.hex_7d.hex_89.Thm_GlobalTheory_DetSqrtCover_isProperMap_covU
-- name    : GlobalTheory.DetSqrtCover.isProperMap_covU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:52.933792+00:00
-- url     : https://prove2.me/theorems/7d8995d3-831e-5bb4-9123-0862b6c8c0e9
-- title:
--   Det Sqrt Cover: is Proper Map cov U
-- statement:
--   The Det Sqrt Cover construction uses the is Proper Map cov U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L161-L174

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Theorems.hex_a2.hex_3f.Thm_GlobalTheory_RealPar_SqInt_isProperMap_covU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory Matrix
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.DetSqrtCover
variable {p q : ℕ}

theorem GlobalTheory.DetSqrtCover.isProperMap_covU (T : GrpData p q) : IsProperMap T.covU := by sorry
