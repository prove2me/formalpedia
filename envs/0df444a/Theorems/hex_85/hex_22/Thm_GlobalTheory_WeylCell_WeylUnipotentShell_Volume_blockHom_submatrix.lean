-- Prove2me | Theorems.hex_85.hex_22.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_submatrix
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.Volume.blockHom_submatrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:09.947451+00:00
-- url     : https://prove2.me/theorems/852220dc-3036-5c16-8c74-0d67c496b0b3
-- title:
--   Volume: block Hom submatrix
-- statement:
--   The Volume construction uses the block Hom submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L87-L93

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory.WeylCell.WeylUnipotentShell.Volume
variable {L : Type} [Field L] {n m : ℕ}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.Volume.blockHom_submatrix (e : Fin m ↪ Fin n) (M : Matrix (Fin n) (Fin n) L)
    (hM : ∀ i j, ((∀ a, i ≠ e a) ∨ ∀ a, j ≠ e a) → M i j = (1 : Matrix (Fin n) (Fin n) L) i j) :
    blockHom e (M.submatrix e e) = M := by sorry
