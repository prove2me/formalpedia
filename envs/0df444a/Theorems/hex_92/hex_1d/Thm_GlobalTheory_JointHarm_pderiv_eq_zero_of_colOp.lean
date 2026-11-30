-- Prove2me | Theorems.hex_92.hex_1d.Thm_GlobalTheory_JointHarm_pderiv_eq_zero_of_colOp
-- name    : GlobalTheory.JointHarm.pderiv_eq_zero_of_colOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:43.442276+00:00
-- url     : https://prove2.me/theorems/921dda38-c650-51fa-afc2-f1bd08956fec
-- title:
--   Joint Harm: pderiv eq zero of col Op
-- statement:
--   The Joint Harm construction uses the pderiv eq zero of col Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L83-L91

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

theorem GlobalTheory.JointHarm.pderiv_eq_zero_of_colOp {I J : Type} [Fintype I] (z : I × J → σ) (t : J)
    {P : MvPolynomial σ ℂ} (h : colOp ℂ z t t P = ((0 : ℕ) : ℂ) • P) (i : I) :
    pderiv (z (i, t)) P = 0 := by sorry
