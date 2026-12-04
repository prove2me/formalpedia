-- Prove2me | Theorems.hex_73.hex_d6.Thm_GlobalTheory_HookDiagram_hookProd_eq_of_mem
-- name    : GlobalTheory.HookDiagram.hookProd_eq_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:09.911577+00:00
-- url     : https://prove2.me/theorems/73d62b15-1644-5664-9ecf-75836deeab71
-- title:
--   Hook Diagram: hook Prod eq of mem
-- statement:
--   The Hook Diagram construction uses the hook Prod eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookProductPosLogEq.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookProductPosLogEq.lean#L7-L48

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HookREqHookProd
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookProductPosLogEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HookDiagram

theorem GlobalTheory.HookDiagram.hookProd_eq_of_mem (μ : YoungDiagram) (n : ℕ) (a : ℕ → ℕ)
    (h : ∀ i j, (i, j) ∈ μ ↔ i < n ∧ j < a i) :
    Formalism.LatticeIndexTer.hookProd μ = GlobalTheory.IndefiniteRowSideFullHecke.SchurTensorLattices.hookProd n a := by sorry
