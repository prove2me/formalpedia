-- Prove2me | Theorems.hex_d3.hex_ec.Thm_GlobalTheory_PieceCov_cm_mulVec
-- name    : GlobalTheory.PieceCov.cm_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:15:52.564932+00:00
-- url     : https://prove2.me/theorems/d3ecde50-283c-54c7-ac24-3bff6e687365
-- title:
--   Piece Cov: cm mul Vec
-- statement:
--   The Piece Cov construction uses the cm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L230-L236

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem GlobalTheory.PieceCov.cm_mulVec {n : ℕ} {κ : Type} [Fintype κ] (φ : E →+* ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (e : κ → Fin n → E) (c : κ → E) :
    cm φ P e *ᵥ (fun i => φ (c i)) = P⁻¹ *ᵥ fun l => φ ((∑ i, c i • e i) l) := by sorry
