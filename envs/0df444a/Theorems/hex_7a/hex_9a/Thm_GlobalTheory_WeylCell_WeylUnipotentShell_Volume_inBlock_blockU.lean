-- Prove2me | Theorems.hex_7a.hex_9a.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_inBlock_blockU
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.Volume.inBlock_blockU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:22.348603+00:00
-- url     : https://prove2.me/theorems/7a9afadc-545c-5922-9a3e-d08b41f003a6
-- title:
--   Volume: in Block block U
-- statement:
--   The Volume construction uses the in Block block U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L156-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L156-L176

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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.Volume.inBlock_blockU (σ : L →+* L) (A : Fin n) (hA : A.rev.val = A.val + 2) (u : (borelU σ 3).U) :
    InBlock A (blockU σ A hA u) := by sorry
