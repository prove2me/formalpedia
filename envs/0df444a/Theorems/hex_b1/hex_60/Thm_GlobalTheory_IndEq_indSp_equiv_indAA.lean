-- Prove2me | Theorems.hex_b1.hex_60.Thm_GlobalTheory_IndEq_indSp_equiv_indAA
-- name    : GlobalTheory.IndEq.indSp_equiv_indAA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:58.998523+00:00
-- url     : https://prove2.me/theorems/b160ca09-2b1d-5b60-b9fd-df2944a98c9e
-- title:
--   Ind Eq: ind Sp equiv ind AA
-- statement:
--   The Ind Eq construction uses the ind Sp equiv ind AA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L85-L93

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndEq.indSp_equiv_indAA (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' : ℕ) (α β : kˣ →* ℂˣ) :
    ∃ e : GlobalTheory.KSplit.indSp a a' α β ≃ₗ[ℂ] IndAA k a a' ![α, β],
      ∀ f x, (e f).1.1 x = (f : GL (Fin (a + a')) k → ℂ) x := by sorry
