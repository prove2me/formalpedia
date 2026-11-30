-- Prove2me | Theorems.hex_72.hex_f2.Thm_GlobalTheory_SgInf_OrbSchur_integrable_majorant
-- name    : GlobalTheory.SgInf.OrbSchur.integrable_majorant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:42:34.108323+00:00
-- url     : https://prove2.me/theorems/72f2e7fd-11b0-5d66-8ecb-62e0befcd2d4
-- title:
--   Orb Schur: integrable majorant
-- statement:
--   The Orb Schur construction uses the integrable majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitalIntegralEqInvDegSmul.lean#L66-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOrbitalIntegralEqInvDegSmul.lean#L66-L103

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_99.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegularStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbSchur
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem GlobalTheory.SgInf.OrbSchur.integrable_majorant (hG : IsClosedSub k r (GG k r)) {μG : Measure (Mt k r)}
    (hμ : IsHaarOn (GG k r) μG) {P : Measure (Mt k r × Mt k r)} [SFinite P]
    (hP : ∀ᵐ p ∂P, (Matrix.of p.1 : Mat k r) ∈ GG k r) {Φ : Mt k r × Mt k r → ℝ} (hΦ : Integrable Φ P)
    {A : ℝ} (hA : 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 < A) :
    Integrable (fun q : (Mt k r × Mt k r) × Mt k r =>
      Φ q.1 * opn (Matrix.of q.1.1 * Matrix.of q.2 : Mat k r) ^ (-A)) (P.prod μG) := by sorry
