-- Prove2me | Theorems.hex_8f.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_Ysupp_nonempty_prod__equiv_prodIrr_succ_41ec6cbdd158
-- name    : P2M_GlobalTheory_CompanionTheory_Ysupp_nonempty_prod__equiv_prodIrr_succ_41ec6cbdd158
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:21.712255+00:00
-- url     : https://prove2.me/theorems/8f1d54ec-4ef5-5c9b-bd8d-8cbf6e3f0cd5
-- title:
--   P2 M Global Theory Companion Theory Ysupp nonempty prod  equiv prod Irr succ 41ec6cbdd158: P2 M Global Theory Companion Theory Ysupp nonempty prod  equiv prod Irr succ 41ec6cbdd158
-- statement:
--   The P2 M Global Theory Companion Theory Ysupp nonempty prod  equiv prod Irr succ 41ec6cbdd158 construction uses the P2 M Global Theory Companion Theory Ysupp nonempty prod  equiv prod Irr succ 41ec6cbdd158 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCuspProdIrr.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCuspProdIrr.lean#L27-L31

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_cc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSubquotientExtTensorRight
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_54.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspProdIrr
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ysupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_Ysupp_nonempty_prod__equiv_prodIrr_succ_41ec6cbdd158 {c : ℕ} (y : Fin (c + 1) → IrrGL k)
    (hd : ∑ a, (y a).1 = (y 0).1 + ∑ a : Fin c, (y a.succ).1) :
    Nonempty ((prod₂ (y 0).rep (prodIrr (fun a : Fin c => y a.succ) rfl)).Equiv (prodIrr y hd)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ysupp».«nonempty_prod₂_equiv_prodIrr_succ» := P2M_GlobalTheory_CompanionTheory_Ysupp_nonempty_prod__equiv_prodIrr_succ_41ec6cbdd158
