-- Prove2me | Theorems.hex_6f.hex_13.Thm_GlobalTheory_SymChain_RowShift_exists_add_row
-- name    : GlobalTheory.SymChain.RowShift.exists_add_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:22:00.405162+00:00
-- url     : https://prove2.me/theorems/6f132399-1207-55bb-b0da-3c52d354baf6
-- title:
--   Row Shift: exists add row
-- statement:
--   The Row Shift construction uses the exists add row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L11-L41

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SymChain.RowShift.exists_add_row {n : Type} [Fintype n] [DecidableEq n] {g : GL n k} (hg : g ∈ KO k n) (a : n) (w : n → k)
    (hw : ∀ s, w s ∈ 𝒪[k]) (h : valuation k ((w ᵥ* (g⁻¹).val) a) < 1) :
    ∃ g' ∈ KO k n, g'.val = g.val + vecMulVec (Pi.single a 1) w ∧
      ∀ μ : kˣ →* ℂˣ, IsTame μ → μ (Matrix.GeneralLinearGroup.det g') = μ (Matrix.GeneralLinearGroup.det g) := by sorry
