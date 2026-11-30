-- Prove2me | Theorems.hex_86.hex_7d.Thm_GlobalTheory_Amp_YjInv_Yj_K
-- name    : GlobalTheory.Amp.YjInv.Yj_K
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:44.763313+00:00
-- url     : https://prove2.me/theorems/867d81e6-db88-57c6-9ae1-a884c92d17b8
-- title:
--   Yj Inv: Yj K
-- statement:
--   The Yj Inv construction uses the Yj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberNormalizedInvariance.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGramNumberNormalizedInvariance.lean#L59-L82

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.YInv
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YjInv
variable {k r j : ℕ}

theorem GlobalTheory.Amp.YjInv.Yj_K (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (γ x : Mat k r) {κ : Mat k r} (hG : κ ∈ GG k r)
    (hκ : κ ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ) :
    Yj k r hj z z' γ (x * κ) = Yj k r hj z z' γ x := by sorry
