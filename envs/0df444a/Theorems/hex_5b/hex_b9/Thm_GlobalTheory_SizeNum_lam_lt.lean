-- Prove2me | Theorems.hex_5b.hex_b9.Thm_GlobalTheory_SizeNum_lam_lt
-- name    : GlobalTheory.SizeNum.lam_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:20:45.690591+00:00
-- url     : https://prove2.me/theorems/5bb9b299-4ae5-5dd6-9685-5f70b1d147c2
-- title:
--   Size Num: lam lt
-- statement:
--   The Size Num construction uses the lam lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MomentPieriNumericsOfSizeHyps.lean#L112-L117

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

theorem GlobalTheory.SizeNum.lam_lt (D : D7) (τ : D.what₂.Tau) (a : Fin (2 * D.R.rS + D.R.k + 1)) (h : a.val < D.R.k - 1) :
    lamD D τ a = ((D.hc τ).v ⟨a.val, h⟩ : ℝ) := by sorry
