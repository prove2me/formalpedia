-- Prove2me | Theorems.hex_7d.hex_df.Thm_GlobalTheory_DetSqrtCover_exists_grpData_map_haar
-- name    : GlobalTheory.DetSqrtCover.exists_grpData_map_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:57.441632+00:00
-- url     : https://prove2.me/theorems/7ddf1dfd-22e5-56ff-809b-427c2b83eae8
-- title:
--   Det Sqrt Cover: exists grp Data map haar
-- statement:
--   The Det Sqrt Cover construction uses the exists grp Data map haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L185-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean#L185-L198

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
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

theorem GlobalTheory.DetSqrtCover.exists_grpData_map_haar : ∀ (p q : ℕ) (μ : Measure (UpqT p q)), μ.IsHaarMeasure →
    ∃ T : GrpData p q, Measure.map T.covU T.haar = μ := by sorry
