-- Prove2me | Theorems.hex_b0.hex_0a.Thm_GlobalTheory_SphJet_vmAct_hasDerivAt
-- name    : GlobalTheory.SphJet.vmAct_hasDerivAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:12.532383+00:00
-- url     : https://prove2.me/theorems/b00ad53f-a13d-564d-b780-b22f267365ce
-- title:
--   Sph Jet: vm Act has Deriv At
-- statement:
--   The Sph Jet construction uses the vm Act has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L153-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L153-L185

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.SphJet.vmAct_hasDerivAt (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (h1 : τ 1 = 1)
    (a₀ : W →ₗ[ℂ] W) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hd : ∀ v, HasDerivAt (fun t : ℝ => τ (NormedSpace.exp ((t : ℂ) • Y))ᴴ v) (a₀ v) 0)
    (G : PiLp 2 (fun _ : Fin n × Fin n => W)) :
    HasDerivAt (fun t : ℝ => vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G) (vmGen a₀ Y G) 0 := by sorry
