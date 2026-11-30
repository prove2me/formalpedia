-- Prove2me | Theorems.hex_a0.hex_77.Thm_GlobalTheory_JointHarm_inner_mixedOp
-- name    : GlobalTheory.JointHarm.inner_mixedOp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:38.643612+00:00
-- url     : https://prove2.me/theorems/a0775b2c-2bb8-4ee8-81ee-bb1e59050d93
-- title:
--   Joint Harm: inner mixed Op
-- statement:
--   The Joint Harm construction uses the inner mixed Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L71-L74

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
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
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}

theorem GlobalTheory.JointHarm.inner_mixedOp (h : IsFockIP ι) {I I' J : Type*} [Fintype I] [Fintype I'] (z : I × J → σ)
    (y : I' × J → σ) (k l : J) (P Q : MvPolynomial σ ℂ) :
    inner ℂ (ι (mixedOp ℂ z y k l P)) (ι Q) = inner ℂ (ι P) (ι (mixedOp ℂ z y l k Q)) := by sorry
