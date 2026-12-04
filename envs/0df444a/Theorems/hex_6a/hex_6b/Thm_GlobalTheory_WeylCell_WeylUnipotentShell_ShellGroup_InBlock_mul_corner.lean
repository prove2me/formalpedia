-- Prove2me | Theorems.hex_6a.hex_6b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_InBlock_mul_corner
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.InBlock.mul_corner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:49.824804+00:00
-- url     : https://prove2.me/theorems/6a6b8211-5218-5db4-8100-e0ea43e7b054
-- title:
--   In Block: mul corner
-- statement:
--   The In Block construction uses the mul corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L89-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L89-L124

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {n : ℕ}
variable {a m a' : Fin n}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.InBlock.mul_corner (ham : m.val = a.val + 1) (hma : a'.val = m.val + 1) {X Y : GL (Fin n) L}
    (hX : InBlock a a' X) (hY : InBlock a a' Y) :
    ((X * Y : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' =
      (X : Matrix (Fin n) (Fin n) L) a a' + (X : Matrix (Fin n) (Fin n) L) a m * (Y : Matrix (Fin n) (Fin n) L) m a' +
        (Y : Matrix (Fin n) (Fin n) L) a a' := by sorry
