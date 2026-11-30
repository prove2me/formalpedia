-- Prove2me | Theorems.hex_bd.hex_76.Thm_PI_WBL_NIS_normIdSm_DD
-- name    : PI.WBL.NIS.normIdSm_DD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:50.197156+00:00
-- url     : https://prove2.me/theorems/bd769c74-f177-5caa-bab2-eebcc323afbe
-- title:
--   NIS: norm Id Sm DD
-- statement:
--   The NIS construction uses the norm Id Sm DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdSet.lean#L51-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdSet.lean#L51-L84

import Definitions.hex_2a.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSm
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_34.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSet
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW Formalism.MainNotions.InverseNormDecayBounds Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem PI.WBL.NIS.normIdSm_DD (hHW : Cv.HaarWAll) (hHN : Cv.HaarNAll)
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hlam : IsHCParam lam) (hds : IsDSHpk k r ε lam σ) {μG : Measure (Mt k r)} (hHaar : IsHaarOn (UH (Hpk k r)) μG)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) {u0 : Fin k → ℝ}
    {π : Mx k r → (Wp →L[ℂ] Wp)} (hπ : IsHCTypeW k r z u0 π) {μW : Measure (Mt k r)}
    (hμW : IsHaarOn (UWset k r z) μW) (hW1 : μW Set.univ = 1) {κ : ℝ≥0∞} (hκ : 0 < κ) (hκt : κ ≠ ⊤)
    {νq : Measure (Mt k r)} (hq : IsQuotMeas μG (Formalism.MainNotions.OnePlaceEstimates.muSof μW (haarLie (Nset k r) κ)) νq) (c : ℂ)
    (hS : SchurOn μG σ) {w0 : H} (hw0 : IsLowUnitH k r ε lam σ w0) {a : ℝ} (ha : 1 ≤ a)
    (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) (hI : DecInfAt σ a)
    (hGg : ∫⁻ x : Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-((a - 1) / 2))) ∂μG < ∞)
    (hSS : ∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-((a - 1) / 2)))
      ∂(μW.prod (haarLie (Nset k r) κ)) < ∞)
    {u v : H} (hu : u ∈ smoothVecs (k := k) (r := r) σ) (hu0 : u ≠ 0) (hv : v ∈ DDsp σ w0) (ξ : Wp) :
    haveI : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
    Integrable (fun x : Mt k r =>
      ‖(∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ (σ (Matrix.of x) u) v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ‖ ^ 2) νq ∧
    l2SG νq (fun g => (∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ (σ g u) v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ) =
      ENNReal.ofReal (‖u‖ ^ 2 *
        (⟪(∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ v v p ∂(μW.prod (haarLie (Nset k r) κ))) ξ, ξ⟫_ℂ).re /
          fdegH μG σ u) := by sorry
