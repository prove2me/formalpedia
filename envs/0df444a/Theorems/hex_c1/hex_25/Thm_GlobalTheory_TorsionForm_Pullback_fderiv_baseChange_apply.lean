-- Prove2me | Theorems.hex_c1.hex_25.Thm_GlobalTheory_TorsionForm_Pullback_fderiv_baseChange_apply
-- name    : GlobalTheory.TorsionForm.Pullback.fderiv_baseChange_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:15.732697+00:00
-- url     : https://prove2.me/theorems/c1253a6d-1f21-560f-8c1b-6ff5f91fcc6a
-- title:
--   Pullback: fderiv base Change apply
-- statement:
--   The Pullback construction uses the fderiv base Change apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10D01PullbackHolomorphic.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10D01PullbackHolomorphic.lean#L13-L26

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback

theorem GlobalTheory.TorsionForm.Pullback.fderiv_baseChange_apply {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℕ}
    (φ : E' → E) (F : Pt E g → W) (P w : Pt E' g) (hφ : DifferentiableAt ℂ φ P.1)
    (hF : DifferentiableAt ℝ F (φ P.1, P.2)) :
    fderiv ℝ (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w =
      fderiv ℝ F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) := by sorry
