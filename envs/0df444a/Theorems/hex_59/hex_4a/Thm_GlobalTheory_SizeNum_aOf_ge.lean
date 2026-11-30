-- Prove2me | Theorems.hex_59.hex_4a.Thm_GlobalTheory_SizeNum_aOf_ge
-- name    : GlobalTheory.SizeNum.aOf_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:58:40.084577+00:00
-- url     : https://prove2.me/theorems/594a299d-3fe6-5990-abb8-e9dd5112a48d
-- title:
--   Size Num: a Of ge
-- statement:
--   The Size Num construction uses the a Of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L19-L29

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum

theorem GlobalTheory.SizeNum.aOf_ge (r : ℕ) (n h : ℝ) (hn : 2 * ((r : ℝ) + 1) ≤ n) (hh : n ^ 19 / 4 ≤ h) :
    n ^ 18 / 32 ≤ Formalism.FourierDecayAlt.ThreeDimData.aOf r h := by sorry
