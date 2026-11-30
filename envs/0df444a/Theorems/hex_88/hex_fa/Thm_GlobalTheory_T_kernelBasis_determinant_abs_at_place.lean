-- Prove2me | Theorems.hex_88.hex_fa.Thm_GlobalTheory_T_kernelBasis_determinant_abs_at_place
-- name    : GlobalTheory.T.kernelBasis_determinant_abs_at_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:34:15.698132+00:00
-- url     : https://prove2.me/theorems/88fa6273-47a0-5d79-9307-20ff80afe302
-- title:
--   T: kernel Basis determinant abs at place
-- statement:
--   The T construction uses the kernel Basis determinant abs at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelBasisDeterminantAbsAtPlaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelBasisDeterminantAbsAtPlaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlace
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_a0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlaceStatement
import Theorems.hex_f2.hex_45.Thm_GlobalTheory_SatakeUnitDeterminantBasis_detB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelBasis_determinant_abs_at_place : ∀ (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (O : GL3Theta.LiftObj D (D.chTw u μ)) (w : D.what₂.places.Pl) (T : GL3Columns.KFTie E O w), T.detB := by sorry
