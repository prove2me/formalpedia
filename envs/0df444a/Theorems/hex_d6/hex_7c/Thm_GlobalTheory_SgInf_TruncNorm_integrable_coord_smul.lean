-- Prove2me | Theorems.hex_d6.hex_7c.Thm_GlobalTheory_SgInf_TruncNorm_integrable_coord_smul
-- name    : GlobalTheory.SgInf.TruncNorm.integrable_coord_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:07:26.813376+00:00
-- url     : https://prove2.me/theorems/d67cf2ad-59d7-5fc6-ac7c-79e0507dca82
-- title:
--   Trunc Norm: integrable coord smul
-- statement:
--   The Trunc Norm construction uses the integrable coord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L38-L46

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
omit [CompleteSpace H]

theorem GlobalTheory.SgInf.TruncNorm.integrable_coord_smul {μ : Measure α} [IsFiniteMeasure μ] {u : α → H} {a : α → Wp} {C D : ℝ}
    (hu : AEStronglyMeasurable u μ) (ha : AEStronglyMeasurable a μ)
    (huC : ∀ᵐ s ∂μ, ‖u s‖ ≤ C) (haD : ∀ᵐ s ∂μ, ‖a s‖ ≤ D) (η : Wp) :
    Integrable (fun s => ⟪a s, η⟫_ℂ • u s) μ := by sorry
