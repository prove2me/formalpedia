-- Prove2me | Theorems.hex_83.hex_5d.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_blockKeepGL_mem_GU
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.blockKeepGL_mem_GU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:30.443533+00:00
-- url     : https://prove2.me/theorems/835de9c4-225e-5004-9411-43679d9d3595
-- title:
--   Weyl Unipotent Shell: block Keep GL mem GU
-- statement:
--   The Weyl Unipotent Shell construction uses the block Keep GL mem GU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellUAbsorbUnip.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCellUAbsorbUnip.lean#L59-L76

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellUAbsorbUnip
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
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.blockKeepGL_mem_GU [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} (a : Fin n) (g : GL (Fin n) L)
    (hg : g ∈ unipB L (Fin n)) (hG : g ∈ GU σ n) : blockKeepGL a a.rev g hg ∈ GU σ n := by sorry
