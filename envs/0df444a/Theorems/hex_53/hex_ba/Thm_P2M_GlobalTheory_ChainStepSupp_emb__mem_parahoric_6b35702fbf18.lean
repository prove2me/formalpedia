-- Prove2me | Theorems.hex_53.hex_ba.Thm_P2M_GlobalTheory_ChainStepSupp_emb__mem_parahoric_6b35702fbf18
-- name    : P2M_GlobalTheory_ChainStepSupp_emb__mem_parahoric_6b35702fbf18
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:44:58.167192+00:00
-- url     : https://prove2.me/theorems/53baea44-94b3-5c73-8951-7b11ee34ea7d
-- title:
--   P2 M Global Theory Chain Step Supp emb  mem parahoric 6b35702fbf18: P2 M Global Theory Chain Step Supp emb  mem parahoric 6b35702fbf18
-- statement:
--   The P2 M Global Theory Chain Step Supp emb  mem parahoric 6b35702fbf18 construction uses the P2 M Global Theory Chain Step Supp emb  mem parahoric 6b35702fbf18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupportParahoricBiTransformingDoubleCosets.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupportParahoricBiTransformingDoubleCosets.lean#L64-L80

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_a1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportParahoricBiTransformingLeviDoubleCoset
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
  GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.ChainStepSupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open MeasureTheory ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ChainStepSupp_emb__mem_parahoric_6b35702fbf18 {A D : Type} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D]
    {x : GL A k} {y : GL D k} (hx : x ∈ _root_.GlobalTheory.SplitWeil.KO k A)
    (hy : y ∈ _root_.GlobalTheory.SplitWeil.KO k D) :
    _root_.GlobalTheory.SmGL.emb₂ k (Equiv.refl (A ⊕ D)) (x, y) ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection.parahoric k A D := by sorry

alias «GlobalTheory».«ChainStepSupp».«emb₂_mem_parahoric» := P2M_GlobalTheory_ChainStepSupp_emb__mem_parahoric_6b35702fbf18
