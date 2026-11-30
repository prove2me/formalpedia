-- Prove2me | Theorems.hex_be.hex_94.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_rep_6ef5aaba1c59
-- name    : P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_rep_6ef5aaba1c59
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:02:34.929504+00:00
-- url     : https://prove2.me/theorems/be94e872-c166-58de-a44c-1cd23fec18ab
-- title:
--   P2 M Global Theory Loc GL nonempty prod  equiv prod Irr rep 6ef5aaba1c59: P2 M Global Theory Loc GL nonempty prod  equiv prod Irr rep 6ef5aaba1c59
-- statement:
--   The P2 M Global Theory Loc GL nonempty prod  equiv prod Irr rep 6ef5aaba1c59 construction uses the P2 M Global Theory Loc GL nonempty prod  equiv prod Irr rep 6ef5aaba1c59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivProdIrrTw.lean#L379-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivProdIrrTw.lean#L379-L381

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}

theorem P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_rep_6ef5aaba1c59 (x : Fin 2 → IrrGL k) (hd : ∑ a, (x a).1 = (x 0).1 + (x 1).1) :
    Nonempty ((prod₂ (x 0).rep (x 1).rep).Equiv (prodIrr x hd)) := by sorry

alias «GlobalTheory».«LocGL».«nonempty_prod₂_equiv_prodIrr_rep» := P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_rep_6ef5aaba1c59
