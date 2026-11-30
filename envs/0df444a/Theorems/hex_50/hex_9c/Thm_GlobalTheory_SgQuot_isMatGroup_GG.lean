-- Prove2me | Theorems.hex_50.hex_9c.Thm_GlobalTheory_SgQuot_isMatGroup_GG
-- name    : GlobalTheory.SgQuot.isMatGroup_GG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:09:39.237386+00:00
-- url     : https://prove2.me/theorems/509c0197-3286-57c5-8f4e-920d437b2f77
-- title:
--   Sg Quot: is Mat Group GG
-- statement:
--   The Sg Quot construction uses the is Mat Group GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsQuotMeas.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsQuotMeas.lean#L12-L23

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeil
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgQuot

theorem GlobalTheory.SgQuot.isMatGroup_GG (k r : ℕ) : PI.IsMatGroup (GG k r) := by sorry
