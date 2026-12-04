-- Prove2me | Theorems.hex_76.hex_a0.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_mem_unipLat_wt
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.Volume.mem_unipLat_wt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:39.845468+00:00
-- url     : https://prove2.me/theorems/76a0a401-d624-5118-afde-56d381f30992
-- title:
--   Volume: mem unip Lat wt
-- statement:
--   The Volume construction uses the mem unip Lat wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L239-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureWeylCellOddUnitary.lean#L239-L273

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

theorem GlobalTheory.WeylCell.WeylUnipotentShell.Volume.mem_unipLat_wt {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) (j : ℕ) (w : (borelU σ 3).U) :
    w ∈ unipLat hσ (isWeight_wt j) ↔ Valued.v (w.1.1.val 0 2) ≤ WithZero.exp (j : ℤ) := by sorry
