-- Prove2me | Theorems.hex_bd.hex_73.Thm_GlobalTheory_TorsionForm_SuperconnComp_superconn_comp
-- name    : GlobalTheory.TorsionForm.SuperconnComp.superconn_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:17.422352+00:00
-- url     : https://prove2.me/theorems/bd73fc89-89b0-417b-9431-47250a8ed292
-- title:
--   Superconn Comp: superconn comp
-- statement:
--   The Superconn Comp construction uses the superconn comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionPullbackDifferentiable.lean#L14-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionPullbackDifferentiable.lean#L14-L54

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_e6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphicStatement
import Definitions.hex_36.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMapStatement
import Definitions.hex_ee.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullbackStatement
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiable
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnComp

theorem GlobalTheory.TorsionForm.SuperconnComp.superconn_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (φ : E' → E)
    (β : Fin n → E') (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E' g)
    (hφ : DifferentiableAt ℂ φ P.1) (hτ : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1))
    (hh : DifferentiableAt ℝ h (φ P.1, P.2)) (hh0 : h (φ P.1, P.2) ≠ 0)
    (hs : DifferentiableAt ℝ s (φ P.1, P.2)) :
    superconn (τ ∘ φ) (fun Q => h (φ Q.1, Q.2)) β u (fun Q => s (φ Q.1, Q.2)) P =
      superconn τ h (fun i => fderiv ℂ φ P.1 (β i)) u s (φ P.1, P.2) := by sorry
