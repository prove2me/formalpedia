-- Prove2me | Theorems.hex_74.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_equiv_pos_21994801d04c
-- name    : P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_equiv_pos_21994801d04c
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:47.228509+00:00
-- url     : https://prove2.me/theorems/74c14a35-c5e6-53a0-ad4b-643821b93d0f
-- title:
--   P2 M Global Theory Companion Theory Prod Stage ind  prod Irr equiv pos 21994801d04c: P2 M Global Theory Companion Theory Prod Stage ind  prod Irr equiv pos 21994801d04c
-- statement:
--   The P2 M Global Theory Companion Theory Prod Stage ind  prod Irr equiv pos 21994801d04c construction uses the P2 M Global Theory Companion Theory Prod Stage ind  prod Irr equiv pos 21994801d04c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L52-L57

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

theorem P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_equiv_pos_21994801d04c {p q c r t N : ℕ} (hp : p ≠ 0) (x : Fin p → IrrGL k) (y : Fin q → IrrGL k)
    (w : Fin c → IrrGL k) (hw : List.ofFn w = List.ofFn x ++ List.ofFn y) (hx : ∑ a, (x a).1 = r)
    (hy : ∑ a, (y a).1 = t) (hz : ∑ a, (w a).1 = N) (e : r + t = N) :
    Nonempty ((ind₂ (stdSum e) (extTensor (prodIrr x hx) (prodIrr y hy))).Equiv (prodIrr w hz)) := by sorry

alias «GlobalTheory».«CompanionTheory».«ProdStage».«ind₂_prodIrr_equiv_pos» := P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_equiv_pos_21994801d04c
