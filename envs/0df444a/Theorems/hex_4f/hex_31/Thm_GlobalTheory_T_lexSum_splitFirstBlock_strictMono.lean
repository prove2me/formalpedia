-- Prove2me | Theorems.hex_4f.hex_31.Thm_GlobalTheory_T_lexSum_splitFirstBlock_strictMono
-- name    : GlobalTheory.T.lexSum_splitFirstBlock_strictMono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:41:23.70386+00:00
-- url     : https://prove2.me/theorems/4f3126a4-c1d4-5621-b51b-fda2e066c4fa
-- title:
--   T: lex Sum split First Block strict Mono
-- statement:
--   The T construction uses the lex Sum split First Block strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LexSumSplitFirstBlockStrictMonoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LexSumSplitFirstBlockStrictMonoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LexSumSplitFirstBlockStrictMono
import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LexSumSplitFirstBlockStrictMonoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lexSum_splitFirstBlock_strictMono : ∀ (s : ℕ) (t : Fin (s + 1) → ℕ), StrictMono fun c : Fin (t 0) ⊕ₗ (Σₗ i : Fin s, Fin (t i.succ)) => (Sum.elim (fun j => toLex (⟨0, j⟩ : Σ a, Fin (t a))) (fun x => toLex (⟨(ofLex x).1.succ, (ofLex x).2⟩ : Σ a, Fin (t a))) (ofLex c) : Σₗ a, Fin (t a)) := by sorry
