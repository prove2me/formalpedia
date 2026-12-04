-- Prove2me | Theorems.hex_9f.hex_33.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mid_sq_le
-- name    : GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.mid_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:35:25.870941+00:00
-- url     : https://prove2.me/theorems/9f336dc5-32bf-586e-a7e3-695dce40b9c2
-- title:
--   Shell Group: mid sq le
-- statement:
--   The Shell Group construction uses the mid sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean#L158-L167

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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {a m a' : Fin n} {σ : L →+* L}

theorem GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.mid_sq_le (ham : m.val = a.val + 1) (hma : a'.val = m.val + 1) (harev : a.rev = a') (ha'rev : a'.rev = a)
    (hmrev : m.rev = m) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {X : GL (Fin n) L} (hX : X ∈ GU σ n)
    (hB : InBlock a a' X) (hBi : InBlock a a' X⁻¹) {e : WithZero (Multiplicative ℤ)}
    (hc : Valued.v ((X : Matrix (Fin n) (Fin n) L) a a') ≤ e) :
    Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) * Valued.v ((X : Matrix (Fin n) (Fin n) L) a m) ≤ e := by sorry
