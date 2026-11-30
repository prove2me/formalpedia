-- Prove2me | Theorems.hex_4e.hex_9e.Thm_GlobalTheory_SUVol_trace_twist_mul
-- name    : GlobalTheory.SUVol.trace_twist_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:53.927472+00:00
-- url     : https://prove2.me/theorems/4e9ed5bc-7ff4-5836-b22f-d87f43fd45a6
-- title:
--   SUVol: trace twist mul
-- statement:
--   The SUVol construction uses the trace twist mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L138-L143

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {r : ℕ}
variable {H : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.trace_twist_mul (hH : H.det ≠ 0) (A B : Matrix (Fin r) (Fin r) ℂ) :
    (twist H A * twist H B).trace = starRingEnd ℂ (A * B).trace := by sorry
