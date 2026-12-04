-- Prove2me | Theorems.hex_a8.hex_0c.Thm_GlobalTheory_DenseBox_isOpen_box_set
-- name    : GlobalTheory.DenseBox.isOpen_box_set
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:39:40.751148+00:00
-- url     : https://prove2.me/theorems/a80cf0c2-c70f-5fb7-80c3-f1d40f15bb71
-- title:
--   Dense Box: is Open box set
-- statement:
--   The Dense Box construction uses the is Open box set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocallyConstantSupportInvarianceOfDenseRational.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocallyConstantSupportInvarianceOfDenseRational.lean#L8-L14

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_5f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocallyConstantSupportInvarianceOfDenseRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge GlobalTheory.SymBridge
open GlobalTheory GlobalTheory.DenseBox

theorem GlobalTheory.DenseBox.isOpen_box_set {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (A : Type) [Fintype A] (c : kˣ) : IsOpen ((GlobalTheory.StepData.box A c : Submodule 𝒪[k] (A → k)) : Set (A → k)) := by sorry
