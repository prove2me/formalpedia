-- Prove2me | Theorems.hex_76.hex_e9.Thm_GlobalTheory_PieceCov_det_gram_cols
-- name    : GlobalTheory.PieceCov.det_gram_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:28:28.724308+00:00
-- url     : https://prove2.me/theorems/76e964dc-f307-4366-a9e7-2a3c5c81bf16
-- title:
--   Piece Cov: det gram cols
-- statement:
--   The Piece Cov construction uses the det gram cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L13-L33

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

theorem GlobalTheory.PieceCov.det_gram_cols {n j r : Type} [Fintype n] [Fintype j] [Fintype r] [DecidableEq j] [DecidableEq r]
    (A : Matrix n j ℂ) (B U : Matrix n r ℂ) (C : Matrix j r ℂ) (hU : Uᴴ * U = 1) (hA : Uᴴ * A = 0)
    (hB : B = A * C + U * (Uᴴ * B)) :
    ((fromCols A B)ᴴ * fromCols A B).det.re = (Aᴴ * A).det.re * ‖(Uᴴ * B).det‖ ^ 2 := by sorry
