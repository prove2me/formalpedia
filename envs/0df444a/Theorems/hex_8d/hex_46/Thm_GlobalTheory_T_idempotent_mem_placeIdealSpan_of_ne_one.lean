-- Prove2me | Theorems.hex_8d.hex_46.Thm_GlobalTheory_T_idempotent_mem_placeIdealSpan_of_ne_one
-- name    : GlobalTheory.T.idempotent_mem_placeIdealSpan_of_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:25:34.80584+00:00
-- url     : https://prove2.me/theorems/8d463718-918f-5d51-959c-60f1067b41de
-- title:
--   T: idempotent mem place Ideal Span of ne one
-- statement:
--   The T construction uses the idempotent mem place Ideal Span of ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMemPlaceIdealSpanOfNeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMemPlaceIdealSpanOfNeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOne
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idempotent_mem_placeIdealSpan_of_ne_one : ∀ (D : D7) (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k), ¬ GlobalTheory.Mem.SymFrame.EwAt X (D.naut.plGw kv.1 kv.2) → X.ew ∈ GlobalTheory.Mem.SymChar.wInt X (D.naut.plGw kv.1 kv.2) := by sorry
