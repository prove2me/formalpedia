-- Prove2me | Theorems.hex_a6.hex_37.Thm_GlobalTheory_LoopC_RowSplit_pair_idSpan
-- name    : GlobalTheory.LoopC.RowSplit.pair_idSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:13.966525+00:00
-- url     : https://prove2.me/theorems/a637a26b-bacf-5636-b497-f9a6eff7da73
-- title:
--   Row Split: pair id Span
-- statement:
--   The Row Split construction uses the pair id Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameFixingIsometrySplitRowLattice.lean#L203-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameFixingIsometrySplitRowLattice.lean#L203-L219

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}

theorem GlobalTheory.LoopC.RowSplit.pair_idSpan {e f : Fin r → S.V} (h : IsHyp e f) {B : Fin r → FI E} (h0 : ∀ a, B a ≠ 0)
    {x : S.V} (hx : x ∈ idSpan (fun a => (B a)⁻¹) e) (a : Fin r) {β : E} (hβ : β ∈ B a) :
    IsIntegral ℤ (β * S.hT (f a) x) := by sorry
