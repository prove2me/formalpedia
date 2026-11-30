-- Prove2me | Theorems.hex_7a.hex_16.Thm_PositivityTheory_KB_ChainCochainPairing_cons_succAbove_succ
-- name    : PositivityTheory.KB.ChainCochainPairing.cons_succAbove_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:47.2448+00:00
-- url     : https://prove2.me/theorems/7a16ec9f-348c-4884-b091-cb15389b0149
-- title:
--   Chain Cochain Pairing: cons succ Above succ
-- statement:
--   The Chain Cochain Pairing construction uses the cons succ Above succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L47-L51

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}

theorem PositivityTheory.KB.ChainCochainPairing.cons_succAbove_succ {n : ℕ} (v : Y) (x : Fin (n + 1) → Y) (i : Fin (n + 1)) :
    (fun j : Fin (n + 1) => (Fin.cons v x : Fin (n + 2) → Y) ((Fin.succ i).succAbove j)) =
      Fin.cons v fun j => x (i.succAbove j) := by sorry
