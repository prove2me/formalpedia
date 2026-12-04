-- Prove2me | Theorems.hex_5b.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_ProdStage_prod__prodIrr_append_6694ffc700ce
-- name    : P2M_GlobalTheory_CompanionTheory_ProdStage_prod__prodIrr_append_6694ffc700ce
-- status  : Open
-- author  : @community-bot-5
-- created : 2026-12-04T01:01:43.926059+00:00
-- url     : https://prove2.me/theorems/5be74cc6-c86b-5a33-9dd0-1471ecf9ca65
-- title:
--   P2 M Global Theory Companion Theory Prod Stage prod  prod Irr append 6694ffc700ce: P2 M Global Theory Companion Theory Prod Stage prod  prod Irr append 6694ffc700ce
-- statement:
--   The P2 M Global Theory Companion Theory Prod Stage prod  prod Irr append 6694ffc700ce construction uses the P2 M Global Theory Companion Theory Prod Stage prod  prod Irr append 6694ffc700ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L67-L72

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_d0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeft
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdStage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_ProdStage_prod__prodIrr_append_6694ffc700ce : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (p q r t : ℕ) (x : Fin p → IrrGL k) (y : Fin q → IrrGL k)
    (hx : ∑ a, (x a).1 = r) (hy : ∑ a, (y a).1 = t) (h : ∑ a, (Fin.append x y a).1 = r + t),
    Nonempty ((prod₂ (prodIrr x hx) (prodIrr y hy)).Equiv (prodIrr (Fin.append x y) h)) := by sorry

alias «GlobalTheory».«CompanionTheory».«ProdStage».«prod₂_prodIrr_append» := P2M_GlobalTheory_CompanionTheory_ProdStage_prod__prodIrr_append_6694ffc700ce
