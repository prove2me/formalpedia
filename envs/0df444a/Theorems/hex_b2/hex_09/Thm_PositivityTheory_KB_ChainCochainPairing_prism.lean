-- Prove2me | Theorems.hex_b2.hex_09.Thm_PositivityTheory_KB_ChainCochainPairing_prism
-- name    : PositivityTheory.KB.ChainCochainPairing.prism
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:54.06163+00:00
-- url     : https://prove2.me/theorems/b209cfa0-3bd9-49b6-a27d-7e2bddade719
-- title:
--   Chain Cochain Pairing: prism
-- statement:
--   The Chain Cochain Pairing construction uses the prism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L71-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L71-L130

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

theorem PositivityTheory.KB.ChainCochainPairing.prism (n : ℕ) (F : (Fin (n + 1) → Y) → ℝ) (a b : Fin (n + 1) → Y) :
    pr (n + 1) (cob F) a b +
        ∑ l : Fin (n + 1), (-1 : ℝ) ^ (l : ℕ) * pr n F (fun j => a (l.succAbove j)) (fun j => b (l.succAbove j)) =
      F b - F a := by sorry
