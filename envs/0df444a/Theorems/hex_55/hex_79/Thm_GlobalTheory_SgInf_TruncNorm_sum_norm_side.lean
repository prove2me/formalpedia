-- Prove2me | Theorems.hex_55.hex_79.Thm_GlobalTheory_SgInf_TruncNorm_sum_norm_side
-- name    : GlobalTheory.SgInf.TruncNorm.sum_norm_side
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:26.368223+00:00
-- url     : https://prove2.me/theorems/5579f88e-0b56-5127-8b51-28cc2200aa50
-- title:
--   Trunc Norm: sum norm side
-- statement:
--   The Trunc Norm construction uses the sum norm side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L231-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalTwoSided.lean#L231-L270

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
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem GlobalTheory.SgInf.TruncNorm.sum_norm_side [CompleteSpace H] {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)}
    (hμ : IsHaarOn S μ) (hU : IsUnimod S μ) {Om : Set (Mt k r)} (hO : MeasurableSet Om) (hfin : μ Om < ⊤)
    {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn S σ) {P : Mat k r → (Wp →L[ℂ] Wp)} (hP : IsURepOn S P)
    (y : H) (ξ : Wp) (hy : Integrable (fun p : Mt k r => coef σ y y (Matrix.of p)) μ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ Wp) :
    ∑ i, ⟪∫ s in Om, ⟪P (Matrix.of s)⁻¹ ξ, e i⟫_ℂ • σ (Matrix.of s)⁻¹ y ∂μ,
        ∫ s in Om, ⟪P (Matrix.of s)⁻¹ ξ, e i⟫_ℂ • σ (Matrix.of s)⁻¹ y ∂μ⟫_ℂ =
      ∫ p, ((μ {s | s ∈ Om ∧ lmulM (Matrix.of p) s ∈ Om}).toReal : ℂ) *
        (coef σ y y (Matrix.of p) * ⟪ξ, P (Matrix.of p)⁻¹ ξ⟫_ℂ) ∂μ := by sorry
