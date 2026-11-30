-- Prove2me | Theorems.hex_60.hex_98.Thm_GlobalTheory_IwConstApprox_nrm_sub_proj_le_sq
-- name    : GlobalTheory.IwConstApprox.nrm_sub_proj_le_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:13.516876+00:00
-- url     : https://prove2.me/theorems/6098c308-63b8-575b-af5b-de46dba09be0
-- title:
--   Iw Const Approx: nrm sub proj le sq
-- statement:
--   The Iw Const Approx construction uses the nrm sub proj le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutOutSubgroupTangentSecondOrderHilbertSchmidt.lean#L20-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutOutSubgroupTangentSecondOrderHilbertSchmidt.lean#L20-L85

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConstApprox
variable {n : ℕ}

theorem GlobalTheory.IwConstApprox.nrm_sub_proj_le_sq (n : ℕ) (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (d : ℕ)
    (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (h : IsCut ε S E) (g : Formalism.REAL.UJ ε) (hg : g ∈ S) :
    nrm (uMat g - 1 - cmb E (crd E (uMat g - 1))) ≤ nrm (uMat g - 1) ^ 2 := by sorry
