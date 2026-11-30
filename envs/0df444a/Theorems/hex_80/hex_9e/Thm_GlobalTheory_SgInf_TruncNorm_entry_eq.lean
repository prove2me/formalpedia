-- Prove2me | Theorems.hex_80.hex_9e.Thm_GlobalTheory_SgInf_TruncNorm_entry_eq
-- name    : GlobalTheory.SgInf.TruncNorm.entry_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:09:39.425438+00:00
-- url     : https://prove2.me/theorems/809e4871-76ae-4d26-9859-c91066e689c5
-- title:
--   Trunc Norm: entry eq
-- statement:
--   The Trunc Norm construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L55-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L55-L86

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.SgInf.TruncNorm.entry_eq [CompleteSpace Wp] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α → H} {a : α → Wp} {v : β → H} {b : β → Wq} {C D C' D' : ℝ}
    (hu : AEStronglyMeasurable u μ) (ha : AEStronglyMeasurable a μ)
    (huC : ∀ᵐ s ∂μ, ‖u s‖ ≤ C) (haD : ∀ᵐ s ∂μ, ‖a s‖ ≤ D)
    (hv : AEStronglyMeasurable v ν) (hb : AEStronglyMeasurable b ν)
    (hvC : ∀ᵐ s ∂ν, ‖v s‖ ≤ C') (hbD : ∀ᵐ s ∂ν, ‖b s‖ ≤ D') (T : H →L[ℂ] H) (η : Wp) (η' : Wq) :
    ⟪η, (∫ p, ⟪u p.1, T (v p.2)⟫_ℂ • rk1 (a p.1) (b p.2) ∂(μ.prod ν)) η'⟫_ℂ =
      ⟪∫ s, ⟪a s, η⟫_ℂ • u s ∂μ, T (∫ t, ⟪b t, η'⟫_ℂ • v t ∂ν)⟫_ℂ := by sorry
