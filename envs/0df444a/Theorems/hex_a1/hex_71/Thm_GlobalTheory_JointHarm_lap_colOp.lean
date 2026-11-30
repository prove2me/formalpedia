-- Prove2me | Theorems.hex_a1.hex_71.Thm_GlobalTheory_JointHarm_lap_colOp
-- name    : GlobalTheory.JointHarm.lap_colOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:57.316543+00:00
-- url     : https://prove2.me/theorems/a1716df6-6e80-53bf-9d43-3057760cd808
-- title:
--   Joint Harm: lap col Op
-- statement:
--   The Joint Harm construction uses the lap col Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L28-L36

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {k l n : ℕ}

theorem GlobalTheory.JointHarm.lap_colOp [DecidableEq σ] (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) {I J : Type}
    [Fintype I] (x : I × J → σ) (a b : J) {P : MvPolynomial σ ℂ} (hP : P ∈ harmSub z y) (i j) :
    ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) (colOp ℂ x a b P)) =
      ∑ t, ∑ c, (if z (i, t) = x (c, a) then pderiv (x (c, b)) (pderiv (y (j, t)) P) else 0) +
      ∑ t, ∑ c, (if y (j, t) = x (c, a) then pderiv (z (i, t)) (pderiv (x (c, b)) P) else 0) := by sorry
