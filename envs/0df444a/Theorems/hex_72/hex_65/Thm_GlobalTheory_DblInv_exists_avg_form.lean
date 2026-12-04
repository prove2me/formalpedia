-- Prove2me | Theorems.hex_72.hex_65.Thm_GlobalTheory_DblInv_exists_avg_form
-- name    : GlobalTheory.DblInv.exists_avg_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:15.673348+00:00
-- url     : https://prove2.me/theorems/726564d8-bb8e-552d-a377-4ca3db34e112
-- title:
--   Dbl Inv: exists avg form
-- statement:
--   The Dbl Inv construction uses the exists avg form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAvgForm.lean#L140-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAvgForm.lean#L140-L206

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Definitions.hex_9e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegral
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_ce.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFourierJacobiSubgroupIffParabolicMulColumn
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAvgForm
import Theorems.hex_ca.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FourierJacobiAverage_app_coe
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents RFJ app_coe)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth orbit_locallyConstant opL)
noncomputable section
open GlobalTheory GlobalTheory.DblInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {n₀ n₁ n₂ : Type} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

theorem GlobalTheory.DblInv.exists_avg_form {ρ : ℕ} (hcρ : c + 1 = 2 * ρ) {ψ : AddChar k Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {ν : Measure k} (hν : IsSelfDual ψ ν) {μ₁ μ₂ : kˣ →* ℂˣ} (hμ₂ : IsOpen (μ₂.ker : Set kˣ))
    {τ : Representation ℂ (GL (n₂ ⊕ Fin c) k) A}
    {T : SB (Matrix n₁ n₀ k) →ₗ[ℂ] SB (Matrix n₂ n₁ k) →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hT : TriPos ψ μ₁ μ₂ ρ τ T) (v : A) :
    ∃ (ρ₁ : Representation ℂ (GL (n₁ ⊕ Fin (c + 1)) k) (SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k)))
      (B : SB (Matrix n₁ n₀ k) →ₗ[ℂ] SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k) →ₗ[ℂ] ℂ),
      IsSrc μ₂ ρ₁ ∧ BilPos ψ μ₁ (ρ + 1) ρ₁ B ∧
      ∀ (Φ₁ : Matrix (n₁ ⊕ Fin (c + 1)) (n₀ ⊕ Fin (c + 1 + 1)) k → ℂ)
        (Φ₂ : SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k)) h w,
        HasTensorVal (fun Ψ Φ₀ => app (T Ψ) (opEFJ ψ ν ρ Φ₀.1 (om μ₂ h 1 Φ₂.1)) v) (fl ψ ν μ₁ ρ (om μ₁ 1 h Φ₁)) w →
        w = ∫ β : n₁ → k, tInt ψ ν μ₁ (ρ + 1) ρ₁ B Φ₂ Φ₁ (colE (c + 1) (ρ + 1) β * h) ∂(Measure.pi fun _ => ν) := by sorry
