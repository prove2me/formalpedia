-- Prove2me | Theorems.hex_76.hex_83.Thm_GlobalTheory_SizeNum_AG_le
-- name    : GlobalTheory.SizeNum.AG_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:58:34.687135+00:00
-- url     : https://prove2.me/theorems/7683c6c4-a550-5a79-b31d-24a2e4f933b3
-- title:
--   Size Num: AG le
-- statement:
--   The Size Num construction uses the AG le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L31-L40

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

theorem GlobalTheory.SizeNum.AG_le (k r : ℕ) (n : ℝ) (hn : n = 2 * r + k + 1) :
    0 ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r ∧ Formalism.FourierDecayAlt.ThreeDimData.AG k r ≤ 4 * n ^ 2 := by sorry
