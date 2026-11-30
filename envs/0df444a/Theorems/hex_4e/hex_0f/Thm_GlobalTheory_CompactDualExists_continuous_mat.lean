-- Prove2me | Theorems.hex_4e.hex_0f.Thm_GlobalTheory_CompactDualExists_continuous_mat
-- name    : GlobalTheory.CompactDualExists.continuous_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:11:34.087163+00:00
-- url     : https://prove2.me/theorems/4e0fd2db-b827-5347-a891-dbdeb589bc25
-- title:
--   Compact Dual Exists: continuous mat
-- statement:
--   The Compact Dual Exists construction uses the continuous mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyCompactDualHaar.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyCompactDualHaar.lean#L169-L170

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualExists

theorem GlobalTheory.CompactDualExists.continuous_mat {P Q : ℕ} : Continuous (UpqT.mat (P := P) (Q := Q)) := by sorry
