-- Prove2me | Theorems.hex_7a.hex_16.Thm_GlobalTheory_BesselMapOne_exists_form
-- name    : GlobalTheory.BesselMapOne.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:04.655451+00:00
-- url     : https://prove2.me/theorems/7a162429-0a33-53f6-8559-5f7626e17a2c
-- title:
--   Bessel Map One: exists form
-- statement:
--   The Bessel Map One construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L396-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L396-L436

import Mathlib
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_a6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContDiffOnIffLocalExtension
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.BesselMapOne
open PI.UpqRep PI.HwUniqW GlobalTheory.RealBessel PI.BesselMapUniq GlobalTheory.SmVec
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.BesselMapOne.exists_form (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.QuantumDeterminants.UH (Hpk k r)) σ) {z : Fin (2 * r + k + 1) → ℂ}
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : IsFrameW k r z g)
    {ψ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → ℂ} (hψ : ψ 1 = 1) {u : Fin k → ℝ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (W →L[ℂ] W)}
    (hπ : IsHCTypeU k u fun h => π (g * blockW k r h * g⁻¹)) {B : H → W}
    (hB : IsBesselMapSm (k := k) (r := r) z ψ σ π B) :
    ∃ β ∈ besselForms (Hpk k r) 1 (g * colW k r) (colE k r) ψ σ (contra fun h => π (g * blockW k r h * g⁻¹))
      (smSub (Hpk k r) σ), ∀ l x, β l x = l (B x) := by sorry
