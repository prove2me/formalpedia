-- Prove2me | Theorems.hex_88.hex_4d.Thm_GlobalTheory_Grid_Sep_density_sob
-- name    : GlobalTheory.Grid.Sep.density_sob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:09:49.658656+00:00
-- url     : https://prove2.me/theorems/884d5f06-0178-530e-bd0e-c419ad91cb94
-- title:
--   Sep: density sob
-- statement:
--   The Sep construction uses the density sob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MultTEqZero.lean#L150-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MultTEqZero.lean#L150-L221

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid GlobalTheory.Grid.Sep

theorem GlobalTheory.Grid.Sep.density_sob {n : ℕ} {ε : Fin n → Bool} {H ι : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hG : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ) (hi : IsIrredOn (UJset ε) σ) (ℓ : ι → (H →ₗ[ℂ] ℂ))
    (hℓ : ∀ i, Sobolev₂ (lieG G) (trRep σ P) (ℓ i)) (v : ι → H) (hv : ∀ i, v i ∈ smSub G (trRep σ P))
    (h0 : ∀ g ∈ UJset ε, ∑ i, ℓ i (σ g (v i)) = 0) (A : H →ₗ[ℂ] H) (hA : ∀ i, A (v i) ∈ smSub G (trRep σ P)) :
    ∑ i, ℓ i (A (v i)) = 0 := by sorry
