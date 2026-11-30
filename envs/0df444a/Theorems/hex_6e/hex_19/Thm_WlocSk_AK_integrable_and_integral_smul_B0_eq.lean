-- Prove2me | Theorems.hex_6e.hex_19.Thm_WlocSk_AK_integrable_and_integral_smul_B0_eq
-- name    : WlocSk.AK.integrable_and_integral_smul_B0_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:21:29.205052+00:00
-- url     : https://prove2.me/theorems/6e19cbc7-1654-5e35-9155-8550c4104015
-- title:
--   AK: integrable and integral smul B0 eq
-- statement:
--   The AK construction uses the integrable and integral smul B0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AKindR.lean#L31-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AKindR.lean#L31-L151

import Definitions.hex_76.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_RepresentationContinuous
import Definitions.hex_73.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AKindR
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.AK
open WlocSk WlocSk.PtD Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
  {σ : Mat k r → (H →L[ℂ] H)} {π : Mat k r → (Vp →L[ℂ] Vp)}

theorem WlocSk.AK.integrable_and_integral_smul_B0_eq (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (hσ : IsURepOn (Gr k r) σ)
    {μG μW μN : Measure (Mt k r)} [SFinite μG] [SFinite μW] [SFinite μN]
    (hGc : μG {x | Matrix.of x ∉ Gr k r} = 0)
    (hUWc : IsClosed (UWset k r z)) (hUWG : UWset k r z ⊆ Gr k r)
    (hUWinv : ∀ h ∈ UWset k r z, h⁻¹ ∈ UWset k r z)
    (hπc : ∀ ξ : Vp, ContinuousOn (fun h => π h ξ) (UWset k r z))
    (hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r)
    (w' w : H) (ξ : Vp) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ g ∈ Gr k r, ∫⁻ p, ‖bInt z c σ π w' ξ (σ g w) p‖ₑ ∂(μW.prod μN) ≤
      ENNReal.ofReal (C * opn g ^ N1H k r))
    {β : Mat k r → ℂ} (hβm : AEStronglyMeasurable (fun g : Mt k r => β (Matrix.of g)) μG)
    (hβw : ∫⁻ g, ‖β (Matrix.of g)‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μG < ⊤)
    (hβi : Integrable (fun g : Mt k r => β (Matrix.of g) • σ (Matrix.of g) w) μG)
    (hβr : ∫ g, β (Matrix.of g) • σ (Matrix.of g) w ∂μG = w)
    {x : Mat k r} (hx : x ∈ Gr k r) :
    Integrable (fun g : Mt k r => β (Matrix.of g) • B0 z c σ π μW μN w' ξ (σ (x * Matrix.of g) w)) μG ∧
      ∫ g, β (Matrix.of g) • B0 z c σ π μW μN w' ξ (σ (x * Matrix.of g) w) ∂μG =
        B0 z c σ π μW μN w' ξ (σ x w) := by sorry
